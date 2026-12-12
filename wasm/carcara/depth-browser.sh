#!/bin/sh
# Max nesting depth in Chromium, Firefox and WebKit workers (Playwright image; installs the playwright package, needs network).
# Usage: ./depth-browser.sh [check|elaborate] [chromium firefox webkit]    Env: DIST (default ./dist)
IMG=${PW_IMAGE:-mcr.microsoft.com/playwright:v1.50.0-noble}
HERE=$(cd "$(dirname "$0")" && pwd)
exec docker run --rm --ipc=host -v "$HERE:/wasm:ro" -v "${DIST:-$HERE/dist}:/dist:ro" -e CARCARA_DIST=/dist "$IMG" \
  sh -c 'mkdir -p /tmp/pw && cd /tmp/pw && cp /wasm/depth-browser.mjs . && npm init -y >/dev/null && npm i playwright@1.50.0 >/dev/null 2>&1 && node depth-browser.mjs "$@"' sh "$@"
