#!/bin/sh
# Max nesting depth of a wasm build in Node, in the read-only bridge image: ./depth.sh [parse|check|elaborate] [--trace] [--max N]
# Env: DIST (absolute dist dir, default ./dist), NODE_FLAGS (e.g. --stack-size=3000), IMG.
IMG=${IMG:-proof-visualizer-bridge}
HERE=$(cd "$(dirname "$0")" && pwd)
exec docker run --rm --read-only --tmpfs /tmp --network none -v "$HERE:/wasm:ro" -v "${DIST:-$HERE/dist}:/dist:ro" \
  --entrypoint node "$IMG" $NODE_FLAGS /wasm/depth.mjs --dist /dist "$@"
