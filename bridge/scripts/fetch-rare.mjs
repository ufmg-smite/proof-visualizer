// Re-download cvc5's Alethe RARE rewrite rules for Carcara (--rare-file).
// Usage: npm run fetch:rare [-- --ref <sha|branch>]
import { writeFileSync } from 'node:fs';
import path from 'node:path';

const i = process.argv.indexOf('--ref');
const ref = i !== -1 ? process.argv[i + 1] : 'main';
if (!ref) throw new Error('--ref needs a value');

const api = `https://api.github.com/repos/cvc5/cvc5/commits/${encodeURIComponent(ref)}`;
const sha = ((await (await fetch(api, { headers: { 'User-Agent': 'pv-bridge' } })).json())).sha;
if (!sha) throw new Error(`cannot resolve cvc5 ref ${ref}`);

const url = `https://raw.githubusercontent.com/cvc5/cvc5/${sha}/proofs/alethe/rewrites.eo`;
const res = await fetch(url);
if (!res.ok) throw new Error(`download failed: ${res.status} ${url}`);

// Carcara 7043482 (after its parser fixes) rejects undeclared sort parameters, and two cvc5 rules have them:
// `ite-eq` uses `@T1` for `t2`, which must have the sort of `t1` (both are `ite` branches), and `or-not-refl` declares
// `T0` but uses `@T0`.
const FIXES = [
    ['(declare-rare-rule ite-eq ((@T0 Type) (C Bool) (t1 @T0) (t2 @T1))', '(declare-rare-rule ite-eq ((@T0 Type) (C Bool) (t1 @T0) (t2 @T0))'],
    ['(declare-rare-rule or-not-refl ((T0 Type) (t @T0)', '(declare-rare-rule or-not-refl ((@T0 Type) (t @T0)'],
];
let rules = await res.text();
for (const [bad, good] of FIXES) {
    if (rules.includes(bad)) rules = rules.replace(bad, good);
    else console.warn(`not found, the workaround in fetch-rare.mjs can go: ${bad}`);
}

const header = [
    '; RARE rules used by cvc5 Alethe proofs (for Carcara --rare-file).',
    `; Source: https://github.com/cvc5/cvc5/blob/${sha}/proofs/alethe/rewrites.eo`,
    '; License: BSD 3-Clause (cvc5). Refresh with: npm run fetch:rare',
    '; Local changes: ite-eq (t2 is @T0, not @T1) and or-not-refl (declares @T0, not T0), because Carcara rejects undeclared sort parameters.',
    '',
].join('\n');
const out = path.resolve(import.meta.dirname, '..', 'rare', 'cvc5-rewrites.rare');
writeFileSync(out, header + rules);
console.log(`wrote ${out} (cvc5 ${sha})`);
