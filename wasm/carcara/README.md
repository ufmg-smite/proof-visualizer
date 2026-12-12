# Carcara in WebAssembly

The frontend uses [Carcara](https://github.com/ufmg-smite/carcara) compiled to WebAssembly as "In browser (wasm)" for the
Carcara menu (check, elaborate, slice): `frontend/scripts/fetch-carcara.mjs` copies `dist/` to
`frontend/public/carcara/`, and `frontend/src/solvers/carcaraWasm.ts` runs it in a Worker (see the root README).

## Where the build comes from

This repository builds nothing of its own. It uses **Carcara's own recipe**, `wasm/Dockerfile` in the Carcara repository
(added by [ufmg-smite/carcara#151](https://github.com/ufmg-smite/carcara/pull/151), which grew out of
[#149](https://github.com/ufmg-smite/carcara/issues/149) and [netolcc06/carcara-wasm](https://github.com/netolcc06/carcara-wasm)),
at the commit pinned as `CARCARA_REV` in `bridge/Dockerfile` (currently `7043482ea0335e4146a13449e264299fbb904e8b`, which
includes #151 and [#144](https://github.com/ufmg-smite/carcara/pull/144)). The native bridge runs the same commit, so
both backends behave alike. Carcara's Rust code is not changed and nothing is patched here.

    make carcara-wasm     # from the repo root; the same as the line below
    docker build -f wasm/Dockerfile --target dist -o wasm/carcara/dist \
        https://github.com/ufmg-smite/carcara.git#<CARCARA_REV>

A Git URL is the build context, and `-f wasm/Dockerfile` is resolved inside it (the Dockerfile is not in this repository).
`make carcara-wasm` reads the commit from `bridge/Dockerfile`, so there is one place to bump. CI does the same
(`.github/workflows/ci.yml`, job `wasm-carcara`: `docker/build-push-action` with the Git context and `file:
wasm/Dockerfile`). It needs network access to fetch the source, GMP, rustup and the base image. `make dev`, `web`, `test`
and `build` run it first. To deploy to GitHub Pages by hand, build it (or set `CARCARA_WASM_DIR`) before `npm run deploy`.

What the recipe pins: `emscripten/emsdk:6.0.8`; Rust 1.93.1 (Carcara's `rust-toolchain.toml` says 1.93) via rustup 1.28.2
(SHA256-checked) with the `wasm32-unknown-emscripten` target; GMP 6.3.0 (SHA256-checked, static, no assembly); `cargo build
--locked --profile release-lto`. The `Cargo.toml` and `Cargo.lock` entries (`gmp-mpfr-sys` with `use-system-libs` and
`force-cross` for `target_os = "emscripten"`) are in Carcara itself now. Its `wasm/build.sh` sets the link flags
`-sSTACK_SIZE=8MB -sSTACK_OVERFLOW_CHECK=1 -sALLOW_MEMORY_GROWTH=1 -sMAXIMUM_MEMORY=4GB -sMODULARIZE=1
-sEXPORT_NAME=createCarcara -sINVOKE_RUN=0 -sEXIT_RUNTIME=1 -sEXPORTED_RUNTIME_METHODS=FS,callMain
-sENVIRONMENT=web,worker,node`, and `wasm/emcc-run.sh` wraps the C probe of the `gmp-mpfr-sys` build script. The `dist`
stage runs Carcara's smoke test (`wasm/test.mjs`) first, so every `dist` is tested.

### What the upstream recipe gives us, checked against what the app relies on

| Need | Upstream recipe |
| --- | --- |
| File names | `carcara.js`, `carcara.wasm` (the output names `fetch-carcara.mjs` requires) |
| Licence files | `LICENSE-Carcara.txt` and `GMP-COPYING*.txt`, the same names as before; `fetch-carcara.mjs` copies every `LICENSE*`/`NOTICE*`/`GMP-*` file |
| Profile | `release-lto` (default) |
| `STACK_OVERFLOW_CHECK`, 8 MB stack | both set (`Stack cookie` and the 8388608 stack size are in the glue) |
| `MODULARIZE`, `createCarcara`, `callMain`, `FS`, `INVOKE_RUN=0`, `EXIT_RUNTIME=1` | all set; the worker and the Node scripts use them unchanged |
| Wasm file name in the glue | the glue asks `locateFile` for `carcara.wasm`; `carcara.worker.ts` still maps any `*.wasm` to it, harmless |

Nothing was missing, so no patch or wrapper is needed. What is gone compared with the earlier local build: the build knobs
`OPT_LEVEL`, `CODEGEN_UNITS`, an overridable `STACK_SIZE` and `EXTRA_LINK` through `--build-arg` (upstream's Dockerfile
only has `PROFILE`), and the experiments that needed them (the table below is kept as measured, but its variant rows cannot be
reproduced with the pinned recipe). `STACK_SIZE` and `EXTRA_LINK` are still environment variables of upstream's
`wasm/build.sh` for a build outside Docker.

Measured here (WSL2): a cold build from the Git URL takes a few minutes (GMP, then Carcara); a rebuild with the same
commit hits the Docker layer cache and takes seconds.

| file (`7043482`) | raw | gzip -9 | brotli -q11 |
| --- | ---: | ---: | ---: |
| `carcara.wasm` | 2,804,895 | 1,009,492 | 699,677 |
| `carcara.js` | 71,787 | 20,256 | 17,916 |

(at the earlier commit `20bf49c5` with this repository's own build: 2,740,452 / 982,136 / 680,273 and 71,467 / 20,210 / 17,883).

## Use

    const m = await createCarcara({ print, printErr, locateFile });   // new instance per run (EXIT_RUNTIME=1)
    m.FS.writeFile('/proof.alethe', proof);
    m.FS.writeFile('/problem.smt2', problem);
    const code = m.callMain(['--no-color', 'check', '/proof.alethe', '/problem.smt2', '--allow-int-real-subtyping']);
    // exit(n) is thrown as {status: n}; the in-memory files can still be read after it (slice --sliced-output)

The glue asks `locateFile` for `carcara.wasm`; the app passes one that maps any `*.wasm` to that file (`wasmBinary` was not
honoured).

`run-node.mjs <check|elaborate|slice> <proof> <problem> [--rare FILE] [--from ID] [-d N] [--elaborate]` runs it in Node
with the same command lines as the app and the bridge. `bench.sh` compares it with the native Carcara of the bridge
image (read-only container, no network) on the frontend fixtures: `check` verdict and exit code, `elaborate` output and
`slice` files must be identical, with and without elaboration (step ids `euf` t14 and t2.t4, `lia` t28, `q` t23), plus
timings and a few stress cases. Run `./bench.sh [image]` in WSL/Linux after `docker compose build bridge` and
`make carcara-wasm`. `depth.sh`, `depth-browser.sh` and `timing.sh` measure the nesting limit and the speed of whatever is
in `dist/` (see below). None of the scripts depends on how the build was made; they only read `dist/carcara.js` and
`dist/carcara.wasm`.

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
  WebKit, about 2000 in Node 22 (native: about 2000 to 3000, 5000 aborts). The failure is a catchable `RangeError`
  (Firefox: `InternalError: too much recursion`; WebKit: the emscripten stack check, `Stack overflow! Stack cookie has been
  overwritten`). The app turns all three into "This proof is nested too deeply for the in-browser Carcara ... use the local
  bridge". See "Nesting depth" below.
- **Speed.** About native speed in Node (see the 300,000-step timing below); the issue measured about 3x slower than
  native in Chrome on a very large proof.
- **Fragile build.** It depends on a GMP built outside Cargo, `force-cross` and the `CC` wrapper; that is upstream's to
  keep working, and its CI job builds and smoke tests it on every change.

## Nesting depth

Phase: the **parser**. A name-preserving build (`--profiling-funcs`) shows the cycle `Parser::parse_term` ->
`parse_application` (the largest function of the cycle, about 10k instructions) -> `parse_sequence` -> `parse_term`, three
engine frames per nesting level; `carcara parse` alone fails at the same depth as `check` and `elaborate`. The checker,
elaborator and printer are not what limits `(f (f ... x))` terms. The engine's stack (about 1 MB in V8 and Node, less in
a Chromium worker) is used by the wasm frames themselves, whose size comes from the register spills of those large
functions; the 8 MB `-sSTACK_SIZE` is the separate linear-memory stack (about 1.4 KB per level) and only binds in WebKit.

Measured with `depth.sh` (Node 22, V8 12.4), `depth-browser.sh` (Playwright 1.50: Chromium 133, Firefox 134, WebKit 18.2,
headless, in a Worker) and `timing.sh` (`check` of the 300,000-step synthetic proof in Node, median of 7). The variant rows
were built with this repository's earlier local recipe, whose `--build-arg OPT_LEVEL=... CODEGEN_UNITS=... PROFILE=release
STACK_SIZE=... EXTRA_LINK=...` knobs upstream's Dockerfile does not have; they are kept because they justify the default.
The first row is the pinned upstream build (`7043482`); the second is the default of the earlier commit.

| build | .wasm bytes | Node | Chromium | Firefox | WebKit | 300k steps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **pinned upstream recipe, `7043482`** | 2,804,895 | 2052 | not re-measured | not re-measured | not re-measured | 879 ms |
| default of `20bf49c5` (opt 3, LTO) | 2,740,452 | 2018 | 931 | 1897 | 5689 | 1190 ms |
| codegen-units=1 | 2,566,747 | 2018 | 879 | 1953 | 5498 | 1213 ms |
| no LTO (`PROFILE=release`) | 3,037,517 | 1895 | 904 | 1953 | 6932 | 1186 ms |
| opt 2 | 2,871,561 | 1787 | 855 | 1697 | 5509 | 1292 ms |
| opt 1 | 3,954,218 | 1810 | 876 | 1896 | 6128 | 2086 ms |
| opt s | 2,167,744 | 1955 | 892 | 1897 | 6644 | 1433 ms |
| opt z | 1,854,257 | 2121 | 1005 | 2228 | 6785 | 2678 ms |
| `-sSTACK_SIZE=1MB` | 2,740,452 | 703 (linear stack overflows) | not measured | not measured | not measured | 1166 ms |

`-sSTACK_SIZE=64MB` was built but its browser runs did not finish, so it has no numbers here. Node `--stack-size` was not
measured either. The browser limits of the pinned build were not re-measured (the build is the same configuration as the
earlier default and Node moved by 2 %); the app limit (900) stays the one measured in Chromium.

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

Carcara is Apache-2.0 (`LICENSE-Carcara.txt`; the repository has no `NOTICE` file). GMP is LGPLv3 / GPLv2 dual licensed:
its texts are shipped as `GMP-COPYING*.txt`, and upstream's `wasm/Dockerfile` (pinned sources, SHA256) is the means to
rebuild with another GMP. `fetch-carcara.mjs` ships all of them in `public/carcara/`. The Rust crates linked into the
binary carry their own permissive licences; `cargo` can list them from the locked dependency tree.
