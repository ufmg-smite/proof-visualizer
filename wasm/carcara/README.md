# Carcara in WebAssembly

Builds [Carcara](https://github.com/ufmg-smite/carcara) for the browser with emscripten, in Docker. The frontend uses it
as "In browser (wasm)" for the Carcara menu (check, elaborate, slice): `frontend/scripts/fetch-carcara.mjs` copies `dist/`
to `frontend/public/carcara/`, and `frontend/src/solvers/carcaraWasm.ts` runs it in a Worker (see the root README).

The approach (Rust target `wasm32-unknown-emscripten`, GMP compiled with `emcc`, a 3-line `Cargo.toml` change) comes from
[netolcc06/carcara-wasm](https://github.com/netolcc06/carcara-wasm) and
[ufmg-smite/carcara#149](https://github.com/ufmg-smite/carcara/issues/149); this directory makes it reproducible and pinned.
No change to Carcara's Rust code is needed.

## Build

    make carcara-wasm                         # from the repo root; same as the line below
    docker build -o dist --target dist .      # writes dist/carcara.js, dist/carcara.wasm and the licence texts

`make dev`, `web`, `test` and `build` run `make carcara-wasm` first. To deploy to GitHub Pages by hand, build it (or set
`CARCARA_WASM_DIR`) before `npm run deploy`.

Pinned in the `Dockerfile`: `emscripten/emsdk:6.0.8`; Rust 1.93.1 (Carcara's `rust-toolchain.toml` asks for 1.93) via
rustup 1.28.2 (SHA256-checked) with the `wasm32-unknown-emscripten` target; GMP 6.3.0 (SHA256-checked, static, no assembly,
same recipe as `wasm/verit`); Carcara commit `20bf49c5ce31089ac83118574c888669355aaae1`, the same one as `CARCARA_REV` in
`bridge/Dockerfile`, so the native bridge and the wasm build behave alike. The build is `cargo build --locked
--profile release-lto` (Carcara's own LTO profile).

Measured here (WSL2, 20 threads): cold build without Docker layer cache about 1m50s (GMP, then Carcara; the cargo
registry cache mount was warm); unchanged rebuild 1.5 s; rebuild after touching a build input, with the cargo `target`
cache mount warm, a few seconds; the `.wasm` is byte-identical between builds. Carcara compiles in about 30 s.

| file | raw | gzip -9 | brotli -q11 |
| --- | ---: | ---: | ---: |
| `carcara.wasm` | 2,740,452 | 982,136 | 680,273 |
| `carcara.js` | 71,467 | 20,210 | 17,883 |

The Docker cache mounts (`/opt/cargo/registry`, `/opt/cargo/git`, `target/`) only speed rebuilds up; the artifacts are
copied out in the same `RUN` and leave through the `dist` stage.

### What is patched, and why

- `patches/0001-emscripten-gmp-mpfr-sys.patch` (`Cargo.toml`): for `target_os = "emscripten"` only, depend on
  `gmp-mpfr-sys` with `use-system-libs` and `force-cross`, so `rug` links the GMP built with `emcc` instead of trying to
  build GMP itself. It applies unchanged to the pinned commit (and to the issue's `96c00843`).
- `patches/0002-Cargo.lock-gmp-mpfr-sys.patch` (`Cargo.lock`): the new target-specific dependency adds one line to
  `carcara`'s entry in the lock file. Without it `cargo build --locked` refuses to run. No versions change
  (`gmp-mpfr-sys` stays 1.7.1).
- `emcc-run.sh`: the `gmp-mpfr-sys` build script compiles a C probe with `$CC` and runs it. The wrapper compiles it with
  `emcc` to JS and writes a stub that runs it with `node`. Everything else goes straight to `emcc`.
  (`build.sh` sets both `CC` and `CC_wasm32_unknown_emscripten`: the build script reads plain `CC`.)

### Link flags (`build.sh`)

`-sSTACK_SIZE=8MB -sSTACK_OVERFLOW_CHECK=1 -sALLOW_MEMORY_GROWTH=1 -sMAXIMUM_MEMORY=4GB -sMODULARIZE=1
-sEXPORT_NAME=createCarcara -sINVOKE_RUN=0 -sEXIT_RUNTIME=1 -sEXPORTED_RUNTIME_METHODS=FS,callMain
-sENVIRONMENT=web,worker,node`. The default emscripten stack is 64 KB, which the recursive parser overflows silently
(memory corruption, nonsense errors); 8 MB is the Linux default, and `STACK_OVERFLOW_CHECK=1` is the cheap check the
issue recommends. The glue is used unmodified. No threads, no `SharedArrayBuffer`, so no COOP/COEP headers are needed.

## Use

    const m = await createCarcara({ print, printErr, locateFile });   // new instance per run (EXIT_RUNTIME=1)
    m.FS.writeFile('/proof.alethe', proof);
    m.FS.writeFile('/problem.smt2', problem);
    const code = m.callMain(['--no-color', 'check', '/proof.alethe', '/problem.smt2', '--allow-int-real-subtyping']);
    // exit(n) is thrown as {status: n}; the in-memory files can still be read after it (slice --sliced-output)

The glue asks for the wasm under its link name; the build ships it as `carcara.wasm`, so pass a `locateFile` that maps
any `*.wasm` to it (the app does; `wasmBinary` was not honoured).

`run-node.mjs <check|elaborate|slice> <proof> <problem> [--rare FILE] [--from ID] [-d N] [--elaborate]` runs it in Node
with the same command lines as the app and the bridge. `bench.sh` compares it with the native Carcara of the bridge
image (read-only container, no network) on the frontend fixtures: `check` verdict and exit code, `elaborate` output and
`slice` files must be identical, with and without elaboration (step ids `euf` t14 and t2.t4, `lia` t28, `q` t23), plus
timings and a few stress cases. Run `./bench.sh [image]` in WSL/Linux after `docker compose build bridge`.

## Limitations

- **No external tools.** `--smt-solver`, `--sat-solver`, `--drat-checker` need processes. The app denies those flags and
  never passes them; if they were passed the build fails with `failed to spawn external tool process`. `lia_generic` steps
  stay holes: `check` says `holey` and `elaborate` leaves the step as is, with the warning `encountered "lia_generic" rule,
  ignoring`. The bridge does better: it passes its own cvc5 as `--smt-solver` and replaces the step by a cvc5 proof (see
  the bridge README). The UI says which of the two happened.
  See "Why `--smt-solver` is not wired to the cvc5 wasm" below.
- **No threads.** `--num-threads` greater than 1 and `bench` panic in `checker/parallel.rs`. Do not pass them.
- **4 GB memory limit** (wasm32). Input files are copied into the in-memory filesystem, so a large proof counts twice.
- **Recursion depth.** The recursive parser overflows the JS engine's call stack long before the 8 MB emscripten stack.
  Limit for `(f (f ... x))`: about **900** levels in Chromium workers (Chrome, Edge), about 1900 in Firefox, about 5700 in
  WebKit, 2018 in Node 22 (native: about 2000 to 3000, 5000 aborts). The failure is a catchable `RangeError` (Firefox:
  `InternalError: too much recursion`; WebKit: the emscripten stack check, `Stack overflow! Stack cookie has been
  overwritten`). The app turns all three into "This proof is nested too deeply for the in-browser Carcara ... use the local
  bridge". See "Nesting depth" below.
- **Speed.** About native speed in Node (a 300,000-step synthetic proof checks in 1.26 s vs 1.21 s native); the issue
  measured about 3x slower than native in Chrome on a very large proof.
- **Fragile build.** It depends on a GMP built outside Cargo, `force-cross` and the `CC` wrapper.

## Nesting depth

Phase: the **parser**. A name-preserving build (`--profiling-funcs`) shows the cycle `Parser::parse_term` ->
`parse_application` (the largest function of the cycle, about 10k instructions) -> `parse_sequence` -> `parse_term`, three
engine frames per nesting level; `carcara parse` alone fails at the same depth as `check` and `elaborate`. The checker,
elaborator and printer are not what limits `(f (f ... x))` terms. The engine's stack (about 1 MB in V8 and Node, less in
a Chromium worker) is used by the wasm frames themselves, whose size comes from the register spills of those large
functions; the 8 MB `-sSTACK_SIZE` is the separate linear-memory stack (about 1.4 KB per level) and only binds in WebKit.

Measured with `depth.sh` (Node 22, V8 12.4), `depth-browser.sh` (Playwright 1.50: Chromium 133, Firefox 134, WebKit 18.2,
headless, in a Worker) and `timing.sh` (`check` of the 300,000-step synthetic proof in Node, median of 7). Build options
via `docker build --build-arg OPT_LEVEL=... CODEGEN_UNITS=... PROFILE=release STACK_SIZE=... EXTRA_LINK=...`:

| build | .wasm bytes | Node | Chromium | Firefox | WebKit | 300k steps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| default (opt 3, LTO) | 2,740,452 | 2018 | 931 | 1897 | 5689 | 1190 ms |
| codegen-units=1 | 2,566,747 | 2018 | 879 | 1953 | 5498 | 1213 ms |
| no LTO (`PROFILE=release`) | 3,037,517 | 1895 | 904 | 1953 | 6932 | 1186 ms |
| opt 2 | 2,871,561 | 1787 | 855 | 1697 | 5509 | 1292 ms |
| opt 1 | 3,954,218 | 1810 | 876 | 1896 | 6128 | 2086 ms |
| opt s | 2,167,744 | 1955 | 892 | 1897 | 6644 | 1433 ms |
| opt z | 1,854,257 | 2121 | 1005 | 2228 | 6785 | 2678 ms |
| `-sSTACK_SIZE=1MB` | 2,740,452 | 703 (linear stack overflows) | not measured | not measured | not measured | 1166 ms |

`-sSTACK_SIZE=64MB` was built but its browser runs did not finish, so it has no numbers here. Node `--stack-size` was not
measured either.

Conclusion: no build option moves the limit by more than about 10 %; the best one (`z`) costs 2.2x in speed, so the
default (opt 3 + LTO) stays and the limit is documented instead (`WASM_NESTING_LIMIT` in `carcaraWasm.ts`, 900, the lowest
engine). `STACK_SIZE` only matters below the 8 MB default (1 MB halves V8's depth, via the linear stack) and for WebKit.
A real fix needs Carcara upstream: an iterative parser (or explicit stacks in `parse_term`) and the same for the other
recursive passes (printer, `Rc` drop, polyeq); then depth would be bounded by memory only, also natively.

## Why `--smt-solver` is not wired to the cvc5 wasm

Option 4 of the issue (a `--js-library` function replacing `std::process::Command`) needs the JS side to run cvc5
*synchronously*, inside the call from Carcara's wasm frame. Checked against the shipped cvc5 1.4.2 glue (non-modular):

- Evaluating it in a scoped function (`new Function('Module', 'globalThis', ...)` with `window`, `WorkerGlobalScope`,
  `process` shadowed) works, a synchronous `new WebAssembly.Module` and `new WebAssembly.Instance` work (about 35 ms to
  compile in Node), and a synchronous `instantiateWasm` is accepted.
- But start-up is promise based: the glue ends with `createWasm().then(() => run())`, `createWasm` is an `async
  function`, and `main` only runs from that continuation. In the probe, `instantiateWasm` ran during evaluation and `main`
  (stdout) only after the stack unwound. A wasm-to-JS call cannot return to the event loop, so stdout cannot be had
  synchronously. Without editing the glue (not allowed) there is no hook that avoids this.
- Waiting for a second worker with `Atomics.wait` needs `SharedArrayBuffer`, i.e. COOP/COEP headers, which GitHub Pages
  cannot send.
- Making the call asynchronous instead (JSPI or Asyncify on Carcara) would work in principle but JSPI is not available in
  all supported browsers and Asyncify slows everything down; not shipped.

Upstream change that would make it clean: a library entry point (issue option 3) with a callback or an `ExternalTool`
trait object, so the embedding can answer with a Promise (or run the solver synchronously itself); or a cvc5 build with
`MODULARIZE` and a synchronous start (`INVOKE_RUN=0`, `callMain` after `await createCvc5()` in the same worker, which still
needs an async host call from Carcara).

## Licences

Carcara is Apache-2.0 (`LICENSE-Carcara.txt`; the repository has no `NOTICE` file, the Dockerfile copies one if it
appears). GMP is LGPLv3 / GPLv2 dual licensed: its texts are shipped as `GMP-COPYING*.txt`, and this `Dockerfile`
(pinned sources, SHA256) is the means to rebuild with another GMP. `fetch-carcara.mjs` ships all of them in
`public/carcara/`. The Rust crates linked into the binary carry their own permissive licences; `cargo` can list them from
the locked dependency tree.
