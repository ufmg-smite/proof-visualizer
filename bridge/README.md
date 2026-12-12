# Proof Visualizer bridge

A small local HTTP server that lets the browser app run native `cvc5`, `veriT` and `Carcara`.
Zero runtime dependencies; Node runs the TypeScript sources directly.

## Docker (recommended)

`Dockerfile` builds an image with pinned, hash-verified tools: cvc5 1.4.2 (static release, SHA256 checked), veriT 2026.05
(built from the checked source tarball) and Carcara (built with `cargo install --locked` from a pinned commit, Rust 1.93).
From the repo root, `make dev` starts it with the frontend (`docker-compose.yml`), `make test` runs the tests against the
real tools. Standalone:

```
docker build -t pv-bridge --target runtime .
docker run --rm -p 127.0.0.1:4000:4000 pv-bridge
```

The image sets `HOST=0.0.0.0`; with a non-loopback bind the `Host` header must be in `BRIDGE_ALLOWED_HOSTS`
(compose: `localhost,127.0.0.1,bridge`). Publish the port on `127.0.0.1` only. To bump a tool, change the `ARG`s
(version and SHA256 / commit) at the top of each stage.

## Install and run (without Docker)

Requires Node >= 22.18.

```
cd bridge
npm install        # dev dependencies only (typescript, @types/node)
npm start          # node src/server.ts  (npm run dev = --watch)
```

It listens on `http://127.0.0.1:4000`. The frontend dev server proxies `/api` to it; the hosted app uses
`http://localhost:4000` by default (setting `pv.bridgeUrl` in localStorage changes it).

## Configuration

Optional `bridge.config.json` (copy `bridge.config.example.json`; set `BRIDGE_CONFIG` for another path).
Env overrides: `PORT`, `HOST`, `CVC5_PATH`, `VERIT_PATH`, `CARCARA_PATH`, `BRIDGE_ALLOWED_ORIGINS` (comma separated, added to the allowlist), `BRIDGE_ALLOWED_HOSTS` (comma separated, replaces the Host allowlist used on a non-loopback bind).
Tools that are not configured are auto-detected on `PATH` (`cvc5`, `veriT`/`verit`, `carcara`).

Each tool: `{ "command": "...", "args": ["prefix", "args"], "pathStyle": "native" | "wsl", "defaultArgs": [...] }`.

Linux / macOS:

```json
{ "tools": { "cvc5": { "command": "/usr/local/bin/cvc5" }, "carcara": { "command": "/home/me/.cargo/bin/carcara" } } }
```

Alternative on Windows without Docker, with veriT and Carcara inside WSL (temp paths are converted `C:\Users\..` -> `/mnt/c/Users/..`):

```json
{
    "tools": {
        "cvc5": { "command": "C:\\tools\\cvc5\\bin\\cvc5.exe" },
        "verit": { "command": "wsl", "args": ["-d", "Ubuntu", "--", "veriT"], "pathStyle": "wsl" },
        "carcara": { "command": "wsl", "args": ["-d", "Ubuntu", "--", "/home/me/.cargo/bin/carcara"], "pathStyle": "wsl" }
    }
}
```

Use the absolute path inside WSL: a non-login `wsl carcara` often has no `~/.cargo/bin` on PATH.

Carcara also takes `smtSolver` (cvc5 command for `lia_generic` elaboration, `null` to disable) and `smtSolverArgs`; see below.

Other keys: `allowedOrigins`, `allowedHosts`, `maxConcurrent` (2), `defaultTimeoutMs` (60000), `maxTimeoutMs` (600000), `maxBodyBytes` (64 MB), `maxOutputBytes`.

Windows note: `command` must be a real executable. `.cmd`/`.bat` files cannot be spawned without a shell (the bridge never uses one) and are rejected with an error. Use the `.exe`, or `wsl`.

### Installing the tools

- cvc5: <https://github.com/cvc5/cvc5/releases> (1.4+ for `--proof-format=alethe`).
- Carcara: `cargo install --git https://github.com/ufmg-smite/carcara.git`.
- veriT: <https://verit-solver.org/> (build from source or use a distribution package; no official Windows build, use WSL).

### Carcara defaults and RARE rules

- Every Carcara call gets `--no-color` (clean stderr). `elaborate` and `slice` also get `--no-print-with-sharing` (otherwise Carcara renumbers `@p_N` names, which breaks splicing back into the original proof). Both are global flags placed before the subcommand.
- Default options `--allow-int-real-subtyping` (needed by the cvc5 RARE file and veriT LIA proofs). Configurable via `tools.carcara.defaultArgs`; a user flag of the same name replaces it.
- cvc5 proofs with `rare_rewrite` steps need `--rare-file`. The bridge ships `rare/cvc5-rewrites.rare` (cvc5 `proofs/alethe/rewrites.eo`, pinned commit in its header) and passes it to `check` and `elaborate` (and the elaboration of `slice`). Config `tools.carcara.rareFile` (path relative to `bridge/`, or `null` to disable) changes the default; a request may send `rareFile` (file content) to override it. `--rare-file` in user `args` stays denied.
- Refresh the bundled file: `npm run fetch:rare` (optionally `-- --ref <sha>`). Carcara `7043482` rejects undeclared sort parameters, and cvc5's file has two (`ite-eq` uses `@T1` for `t2`, `or-not-refl` declares `T0` but uses `@T0`), so the bundled file and the fetch script change them to `@T0`; the file header says so. Everything else is cvc5's file as is (also at cvc5 `main`).
- Carcara #144 added the checking options `--check-hole-rewrites`, `--print-egglog`, `--continuous-saturation` and `--rare-check-timeout <ms>` (to validate `TRUST_THEORY_REWRITE` holes with RARE and egglog, in-process). They are not denied, so users may pass them in `args`; at `7043482` the options exist but no engine consumes them yet (the PR says the engine arrives separately), so they change nothing. `--rare-file` is passed exactly as before.
- Since #144 a `hole` step keeps its first argument when it is a string literal (`:args ("trust")`, `("untranslated rewrite")`), so elaborated proofs print it; before, hole arguments were dropped.
- `/api/health` reports `rareFile` (basename or `null`) for Carcara.

### `lia_generic` and the SMT solver (`--smt-solver`)

Carcara can replace `lia_generic` steps (which it otherwise leaves as holes) by a cvc5 proof, but only in `elaborate` (`check` just reports `holey`; `sat_refutation` checking also needs `--sat-solver` and `--drat-checker`, which the bridge never passes). For each such step Carcara writes `(set-option :produce-proofs true)`, the problem prelude, the negated clause as assertions, `(check-sat) (get-proof) (exit)` to the solver's stdin, expects `unsat` on the first line and an Alethe proof after it, and splices that proof in as a subproof.

- The bridge passes `--smt-solver "<cvc5> --lang=smt2 --proof-format-mode=alethe --proof-granularity=theory-rewrite --proof-alethe-res-pivots --proof-elim-subtypes --print-arith-lit-token --tlimit=60000"` to `elaborate` (and to the elaboration of `slice`) when the proof contains a `lia_generic` step. The value is built from the **server configuration only**; user `args` still may not contain `--smt-solver`, `--sat-solver` or `--drat-checker`.
- Which cvc5: `tools.carcara.smtSolver` (a command without spaces; `null` disables it), else the `cvc5` tool when it is a plain executable (no wrapper `args`, no spaces in the path). In the Docker image that is `/usr/local/bin/cvc5` (from `CVC5_PATH`), so nothing needs configuring. With Carcara in WSL and cvc5 a Windows `.exe`, the path is converted to `/mnt/c/...`. `tools.carcara.smtSolverArgs` replaces the flags above (no spaces inside an argument).
- The same option also makes Carcara elaborate `all_simplify` and `rare_rewrite` steps with cvc5, and it fails when that cvc5 proof contains holes. So when the run with the solver fails (exit code other than 0), the bridge runs the elaboration again without it. The responses carry `smtSolver`: `"used"`, `"failed"` (solver run failed, plain result returned; the first stderr is prefixed `[with --smt-solver]`), `"unavailable"` (needed but not configured) or `"unneeded"` (no `lia_generic`).
- cvc5's own proof may keep `hole` steps for rewrites it cannot translate, so the elaborated proof can stay `holey`, but without the `lia_generic` steps. `dsl-rewrite` granularity is not usable here: Carcara checks the solver proof without RARE rules.
- `/api/health` reports `smtSolver` (the command, or `null`) for Carcara.

### Default solver arguments

| Tool  | Defaults                                                                                  | Enforced (always present) |
| ----- | ----------------------------------------------------------------------------------------- | ------------------------- |
| cvc5  | `--dump-proofs --proof-format=alethe --proof-granularity=dsl-rewrite`                     | `--dump-proofs --proof-format=alethe` |
| veriT | `--disable-banner --disable-print-success --proof=- --proof-prune --proof-merge --proof-with-sharing` | `--disable-print-success --proof=-` |

veriT (verified with veriT 2026.05): without `--disable-print-success` it prints a `success` line per command, so it is enforced (the parser also drops stray `success` lines). Flags (from the flags used by SMTCoq, Isabelle and Carcara's `scripts/solve.sh`): `--proof=-` writes the Alethe proof to stdout after the `unsat` line; the other flags prune and share the proof. Override with `defaultArgs` in the config if your build differs. A user flag with the same name as a default replaces it.

## API

All POST bodies are JSON and need `Content-Type: application/json`. Errors are `{ "error": string }` with a 4xx/5xx status.
Every tool result also carries `timedOut: boolean`; on timeout the process is killed and `exitCode` is `null`.

| Endpoint                         | Body                                                                          | Response                                                                    |
| -------------------------------- | ----------------------------------------------------------------------------- | --------------------------------------------------------------------------- |
| `GET /api/health`                | -                                                                             | `{ version, tools: { cvc5, verit, carcara } }`, each `{ path, version }` or `null` (cached 60 s); Carcara also has `rareFile` and `smtSolver` |
| `POST /api/solve`                | `{ solver: 'cvc5'\|'verit', problem, args?, timeoutMs? }`                     | `{ status, proof, stdout, stderr, exitCode, durationMs }`                   |
| `POST /api/carcara/check`        | `{ proof, problem, rareFile?, args?, timeoutMs? }`                                       | `{ valid, holey, stdout, stderr, exitCode, durationMs }`                    |
| `POST /api/carcara/elaborate`    | `{ proof, problem, rareFile?, args?, timeoutMs? }`                                       | `{ proof, smtSolver, stdout, stderr, exitCode, durationMs }`                           |
| `POST /api/carcara/slice`        | `{ proof, problem, from, maxDistance?, elaborate?, rareFile?, args?, timeoutMs? }`       | `{ slicedProof, slicedProblem, elaboratedProof, stdout, stderr, exitCode, durationMs }` |

- `solve`: the first stdout line is the status (`unsat`/`sat`/`unknown`, otherwise `error`; `timeout` when killed). `proof` is the rest of stdout when unsat (CRLF normalized to LF), else `null`.
- `check`: Carcara prints `valid`, `holey` or `invalid` (exit 1 on invalid). `valid` is true for `valid` and `holey`; `holey` flags holes.
- `elaborate`: Carcara prints a `valid`/`holey` status line followed by the elaborated proof; `proof` is the proof without the status line (`null` when exit code is not 0).
- `slice`: runs `carcara slice <proof> <problem> --from <id> [-d N] --sliced-output <a> <b>`. With `elaborate: true` it then elaborates the slice and returns `elaboratedProof` (status line stripped). `stdout`/`stderr`/`exitCode` then cover both steps (exit code of the elaboration, stderr concatenated).
- `timeoutMs` is clamped to `maxTimeoutMs`.

## Security

- Binds to `127.0.0.1`; with a loopback bind the `Host` header must be loopback too (DNS rebinding guard). With a non-loopback bind it must be in `allowedHosts` (default: loopback names).
- `Origin` must be in the allowlist when present (defaults: localhost/127.0.0.1 on ports 3000, 4173 and 8080, `https://ufmg-smite.github.io`, plus config). Requests without `Origin` (curl) are allowed. Preflight answers include `Access-Control-Allow-Private-Network` when asked.
- POST requires `application/json`, which forces a CORS preflight for browser clients. Body limit 64 MB (413).
- Tools are spawned with argument arrays, never through a shell. Each request gets its own temp dir under `os.tmpdir()`, removed afterwards.
- Timeouts kill the process; at most `maxConcurrent` jobs run at once, the rest are queued.
- User `args` deny list (HTTP 400):
    - cvc5: `-o`, `--output`, `--proof-format[-mode]`, `--dump-to`, `--regular-output-channel`, `--diagnostic-output-channel`, `--replay-log`, `--in`, and any bare (positional) argument.
    - veriT: `--proof` (only `-` is useful and it is enforced), `--output`, `--proof-stats`, `--proof-file-from-input`, and any bare argument.
    - Carcara: `-x`, `--sat-ref-checker`, `--sat-solver`, `--drat-checker`, `--smt-solver` (all execute external programs; the bridge itself passes `--smt-solver` with the server-configured cvc5, see above), `--rare-file`, `--sliced-output`, `--from`, `-d`/`--max-distance`, `--eunoia-mech`.
- If you set `HOST` to a non-loopback address, anyone who can reach the port can run your solvers; keep it on loopback or publish only on `127.0.0.1` (Docker).

## Carcara CLI facts used (from `src/bin/cli/main.rs` and `app.rs`, checked at commit `7043482`)

- `check` prints `valid`/`holey`/`invalid` on stdout; on error logs to stderr, prints `invalid`, exits 1.
- `elaborate` prints the status then the proof; `slice` prints the sliced proof to stdout and, with `--sliced-output`, writes files. Since `d173ecbc` the first path is the problem and the second the proof, as the help says; older versions wrote them the other way round, so the bridge classifies the two files by content and works with both.
- Unlike `check`, `slice` accepts only a subset of check options (parsing options such as `-i`), applied to both slice and elaborate steps here.

## Tests

```
make test           # (repo root) all of this in Docker, against the real tools
npm test            # unit + integration (fake veriT/Carcara in test/fakes)
npm run typecheck
PV_TEST_CVC5=/path/to/cvc5 PV_TEST_VERIT=/path/to/veriT npm test   # also runs the real solver tests
PV_TEST_CARCARA=/path/to/carcara npm test   # real Carcara, native
PV_TEST_CARCARA_WSL=1 PV_TEST_CARCARA_WSL_BIN=/home/<user>/.cargo/bin/carcara npm test   # real Carcara in WSL Ubuntu
```
