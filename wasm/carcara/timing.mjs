// Time of `check` on the 300,000-step synthetic proof (the bench's "large synthetic" case) for one build, in Node.
//   CARCARA_DIST=/dist node timing.mjs [steps] [runs]     (see timing.sh)
import { runCarcara, argv } from './run-node.mjs';
import { statSync } from 'node:fs';
import { join } from 'node:path';

const n = Number(process.argv[2] ?? 300000);
const runs = Number(process.argv[3] ?? 5);
const decl = Array.from({ length: n }, (_, i) => `(declare-const c${i} U)`).join('\n');
const problem = `(set-logic QF_UF)\n(declare-sort U 0)\n(declare-fun f (U) U)\n${decl}\n(declare-const x U)\n(assert (not (= x x)))\n(check-sat)\n`;
const steps = Array.from({ length: n }, (_, i) => `(step s${i} (cl (= (f c${i}) (f c${i}))) :rule refl)`).join('\n');
const proof = `(assume a0 (not (= x x)))\n${steps}\n(step t1 (cl (= x x)) :rule refl)\n(step t2 (cl) :rule resolution :premises (a0 t1))\n`;
const ms = [];
for (let i = 0; i < runs; i++) {
  const r = await runCarcara(argv('check', ['/proof.alethe', '/problem.smt2'], null), { '/proof.alethe': proof, '/problem.smt2': problem });
  if (r.code !== 0) throw new Error(`check failed: ${r.stderr}`);
  ms.push(r.ms);
}
ms.sort((a, b) => a - b);
const wasm = statSync(join(process.env.CARCARA_DIST ?? '', 'carcara.wasm')).size;
console.log(JSON.stringify({ steps: n, runs, medianMs: Math.round(ms[ms.length >> 1]), minMs: Math.round(ms[0]), wasmBytes: wasm }));
