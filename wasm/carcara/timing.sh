#!/bin/sh
# Timing of `check` on the 300k-step synthetic proof, in Node in the read-only bridge image. Env: DIST (default ./dist), IMG.
IMG=${IMG:-proof-visualizer-bridge}
HERE=$(cd "$(dirname "$0")" && pwd)
exec docker run --rm --read-only --tmpfs /tmp --network none -v "$HERE:/wasm:ro" -v "${DIST:-$HERE/dist}:/dist:ro" \
  -e CARCARA_DIST=/dist --entrypoint node "$IMG" /wasm/timing.mjs "$@"
