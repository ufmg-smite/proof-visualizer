// Maximum nesting depth of `(f (f ... x))` that a Carcara wasm build handles, by binary search.
//   node [--stack-size=N] depth.mjs [parse|check|elaborate] [--dist DIR] [--max N] [--trace]
// Each probe is a fresh instance, as in the app. A probe passes when Carcara exits 0 (`check` verdict not invalid).
import { createRequire } from 'node:module';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));
const a = process.argv.slice(2);
const opt = (k, d) => (a.includes(k) ? a[a.indexOf(k) + 1] : d);
const cmd = a.find((x) => ['parse', 'check', 'elaborate'].includes(x)) ?? 'check';
const dist = opt('--dist', process.env.CARCARA_DIST ?? join(here, 'dist'));
const max = Number(opt('--max', 20000));
const createCarcara = createRequire(import.meta.url)(join(dist, 'carcara.js'));

const term = (n) => `${'(f '.repeat(n)}x${')'.repeat(n)}`;
function files(depth) {
  const D = term(depth);
  return {
    '/problem.smt2': `(set-logic QF_UF)\n(declare-sort U 0)\n(declare-fun f (U) U)\n(declare-const x U)\n(assert (not (= ${D} ${D})))\n(check-sat)\n`,
    '/proof.alethe': `(assume a0 (not (= ${D} ${D})))\n(step t1 (cl (= ${D} ${D})) :rule refl)\n(step t2 (cl) :rule resolution :premises (a0 t1))\n`,
  };
}

async function probe(depth, trace) {
  let stdout = '', stderr = '';
  const m = await createCarcara({
    locateFile: (p) => join(dist, p.endsWith('.wasm') ? 'carcara.wasm' : p),
    print: (l) => { stdout += l + '\n'; },
    printErr: (l) => { stderr += l + '\n'; },
  });
  for (const [p, d] of Object.entries(files(depth))) m.FS.writeFile(p, d);
  const argv = cmd === 'parse' ? ['--no-color', 'parse', '/proof.alethe', '/problem.smt2']
    : ['--no-color', ...(cmd === 'check' ? [] : ['--no-print-with-sharing']), cmd, '/proof.alethe', '/problem.smt2'];
  try {
    const code = m.callMain([...argv, '--allow-int-real-subtyping']) ?? 0;
    return { ok: code === 0, why: `exit ${code}` };
  } catch (e) {
    if (typeof e?.status === 'number') return { ok: e.status === 0, why: `exit ${e.status}` };
    return { ok: false, why: `${e?.name}: ${e?.message}`, stack: trace ? String(e?.stack).split('\n').slice(0, 40).join('\n') : undefined };
  }
}

let lo = 0, hi = 1;
while (hi <= max && (await probe(hi)).ok) { lo = hi; hi *= 2; }
hi = Math.min(hi, max + 1);
while (hi - lo > 1) {
  const mid = (lo + hi) >> 1;
  if ((await probe(mid)).ok) lo = mid; else hi = mid;
}
const fail = lo < max ? await probe(lo + 1, a.includes('--trace')) : null;
console.log(JSON.stringify({ cmd, stackSize: process.execArgv.join(' ') || 'default', maxDepth: lo, firstFailure: fail?.why }));
if (fail?.stack) console.log(fail.stack);
