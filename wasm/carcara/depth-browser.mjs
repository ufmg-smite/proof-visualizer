// Maximum nesting depth of `(f (f ... x))` in real browser workers (Chromium, Firefox, WebKit via Playwright).
//   CARCARA_DIST=/dist node depth-browser.mjs [check|elaborate] [chromium firefox webkit]
// Run via depth-browser.sh (Playwright image). Each probe is a fresh wasm instance in a fresh worker, like the app.
import { readFileSync } from 'node:fs';
import { createServer } from 'node:http';
import { join } from 'node:path';
import { chromium, firefox, webkit } from 'playwright';

const dist = process.env.CARCARA_DIST ?? '/dist';
const args = process.argv.slice(2);
const cmd = args.find((a) => a === 'check' || a === 'elaborate') ?? 'check';
const wanted = args.filter((a) => ['chromium', 'firefox', 'webkit'].includes(a));
const engines = { chromium, firefox, webkit };

const workerSrc = String.raw`
importScripts('carcara.js');
const term = (n) => '(f '.repeat(n) + 'x' + ')'.repeat(n);
async function probe(cmd, depth) {
  const D = term(depth);
  let err = '';
  const m = await createCarcara({ locateFile: (p) => (p.endsWith('.wasm') ? 'carcara.wasm' : p), print() {}, printErr: (l) => { err += l; } });
  m.FS.writeFile('/problem.smt2', '(set-logic QF_UF)\n(declare-sort U 0)\n(declare-fun f (U) U)\n(declare-const x U)\n(assert (not (= ' + D + ' ' + D + ')))\n(check-sat)\n');
  m.FS.writeFile('/proof.alethe', '(assume a0 (not (= ' + D + ' ' + D + ')))\n(step t1 (cl (= ' + D + ' ' + D + ')) :rule refl)\n(step t2 (cl) :rule resolution :premises (a0 t1))\n');
  const argv = ['--no-color', ...(cmd === 'check' ? [] : ['--no-print-with-sharing']), cmd, '/proof.alethe', '/problem.smt2', '--allow-int-real-subtyping'];
  try { const code = m.callMain(argv) ?? 0; return { ok: code === 0, why: 'exit ' + code + ' ' + err.slice(-200) }; }
  catch (e) { return typeof e.status === 'number' ? { ok: e.status === 0, why: 'exit ' + e.status + ' ' + err.slice(-200) } : { ok: false, why: e.name + ': ' + e.message + ' | stderr: ' + err.slice(-300) }; }
}
onmessage = async (ev) => {
  const { cmd, max } = ev.data;
  let lo = 0, hi = 1;
  while (hi <= max && (await probe(cmd, hi)).ok) { lo = hi; hi *= 2; }
  hi = Math.min(hi, max + 1);
  while (hi - lo > 1) { const mid = (lo + hi) >> 1; if ((await probe(cmd, mid)).ok) lo = mid; else hi = mid; }
  const f = lo < max ? await probe(cmd, lo + 1) : null;
  postMessage({ maxDepth: lo, why: f && f.why });
};
`;

const server = createServer((req, res) => {
  const url = req.url.split('?')[0];
  if (url === '/') { res.setHeader('content-type', 'text/html'); return res.end('<!doctype html><title>depth</title>'); }
  if (url === '/worker.js') { res.setHeader('content-type', 'text/javascript'); return res.end(workerSrc); }
  const file = { '/carcara.js': 'text/javascript', '/carcara.wasm': 'application/wasm' }[url];
  if (!file) { res.statusCode = 404; return res.end(); }
  res.setHeader('content-type', file);
  res.end(readFileSync(join(dist, url)));
}).listen(0, '127.0.0.1');
await new Promise((r) => server.once('listening', r));
const base = `http://127.0.0.1:${server.address().port}`;

for (const name of wanted.length ? wanted : Object.keys(engines)) {
  const browser = await engines[name].launch();
  const page = await browser.newPage();
  await page.goto(base + '/');
  const r = await page.evaluate(
    ({ base, cmd }) => new Promise((resolve) => {
      const w = new Worker(base + '/worker.js');
      w.onmessage = (ev) => resolve(ev.data);
      w.onerror = (ev) => resolve({ error: ev.message });
      w.postMessage({ cmd, max: 20000 });
    }),
    { base, cmd },
  );
  console.log(JSON.stringify({ browser: name, version: browser.version(), cmd, ...r }));
  await browser.close();
}
server.close();
