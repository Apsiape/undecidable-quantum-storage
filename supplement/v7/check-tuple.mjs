import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { ISA, quotedTape, rowBytes } from './typed-tape.mjs';
import { compileReader } from './receiver-machine.mjs';
import { repetitionPlan } from './native-machine.mjs';
import { loadUniversalTable } from './universal-machine.mjs';

const listing = JSON.parse(readFileSync(new URL('LISTINGS/compact-evaluator.json', import.meta.url)));
const quote = quotedTape('./LISTINGS/compact-quote.hex');
assert.deepEqual(quote, rowBytes(listing.rows));
assert.deepEqual(new Set(listing.rows.map(row => row.op)), new Set(ISA.opcodes));

function cyclicComponents(rows) {
  // Kosaraju. SEEK/SEEK_WORD's physical self-edges are charged separately.
  const n = rows.length + 2, transpose = Array.from({ length: n }, () => []);
  const forward = Array.from({ length: n }, (_, i) => {
    const row = rows[i - 2];
    if (!row) return [];
    return [...new Set([row.next, ...(row.op === 'TEST' ? [row.zero] : [])])];
  });
  forward.forEach((children, i) => children.forEach(child => transpose[child].push(i)));
  const visited = new Set(), order = [];
  for (let i = 0; i < n; i++) {
    if (visited.has(i)) continue;
    let todo = [[i, false]];
    while (todo.length > 0) {
      const [v, finishing] = todo.pop();
      if (finishing) order.push(v);
      else if (!visited.has(v)) {
        visited.add(v);
        todo.push([v, true]);
        for (const next of forward[v]) if (!visited.has(next)) todo.push([next, false]);
      }
    }
  }
  visited.clear();
  const cyclic = [];
  for (const v of order.reverse()) {
    if (visited.has(v)) continue;
    const members = [], todo = [v];
    while (todo.length > 0) {
      const u = todo.pop();
      if (!visited.has(u)) {
        visited.add(u);
        members.push(u);
        todo.push(...transpose[u]);
      }
    }
    if (members.length > 1 || forward[v].includes(v)) cyclic.push(members);
  }
  return cyclic.map(members => ({
    members,
    backEdges: members.flatMap(i => forward[i].filter(j => j <= i && members.includes(j))
      .map(j => ({ i, j }))),
  }));
}

const loopHeads = new Map();
for (const [label, pc] of Object.entries(listing.labels)) {
  const [group, suffix] = label.split('.');
  const kind = group.split('@')[0];
  if (kind === 'divmod' && ['lead', 'digits'].includes(suffix) ||
      kind === 'parse-bits' && suffix === 'loop' ||
      kind === 'write-bits' && suffix === 'loop' ||
      kind === 'quote-copy' && suffix === 'check' ||
      kind === 'quote-row-shift' && suffix === 'top') {
    assert.ok(!loopHeads.has(pc), label);
    loopHeads.set(pc, { kind, range: listing.regions[group] });
  }
}
const loops = {};
for (const cycle of cyclicComponents(listing.rows)) {
  assert.equal(cycle.backEdges.length, 1);
  const old = loopHeads.get(cycle.backEdges[0].j);
  assert.ok(old, 'unaccounted cycle closes at ' + cycle.backEdges[0].j);
  assert.ok(cycle.members.every(pc => old.range[0] <= pc && pc <= old.range[1]));
  loops[old.kind] = (loops[old.kind] ?? 0) + 1;
  loopHeads.delete(cycle.backEdges[0].j);
}
assert.equal(loopHeads.size, 0);
console.log('back-edge certificate:', JSON.stringify(loops));

const w = 10_000_000_000n, q = w * w, A = w ** 3n, B = 128n * q, v = w ** 4n;
const d = 4n * w + 8n, M = 128n * d, delta = 1024n * q, m = w / 5n, M0 = 2n * w / 5n;
const H0 = 2n * q + 2n, d0 = (2n * A + 4n) * H0, d1 = q * d0;
const density = 2_000_000n, seed = 200n * A * d1, seedTrials = 6n * seed + 4n * w ** 6n + 21n;
const transport = 50n * A * d1 + seedTrials * (5n * d0 + 1n) + w ** 6n + 2n * d0 + 20n;
const rearCone = 3n * v * d0 + 2n * w ** 6n + 12n * d0 + 20n;
const dates = 2n * (50n * A * d1 + seed + 4n * w ** 6n + 24n);
const bitLength = n => n === 0n ? 0n : BigInt(n.toString(2).length);
const bound2 = (exponent, n) => n >= 0n && exponent >= bitLength(n);
const P0gt = n => bound2(w, n);
const ratio32gt = n => bound2(w / 2n, n); // (3/2)^2 > 2
const ratio43gt = n => bound2(w / 3n, n); // (4/3)^3 > 2
function pass(label, proposition) {
  assert.ok(proposition, label);
  console.log('holds:', label);
}
// A 'holds:' line evaluates the integer inequality that its label names. A COMPONENT CHECK line evaluates
// only the supporting integer conditions written out in the line; the argument that links them to the
// estimate named after the semicolon is in the cited document.
function component(label, proposition) {
  assert.ok(proposition, label);
  console.log('COMPONENT CHECK', label);
}

console.log('\nAppendix A.1 native geometry and clock (T = Gamma in the paper)');
pass('w floors 2, 10^5, 10^9, 10^10', w >= 10n ** 10n);
pass('ordinary-start bands', 2n * (20n * A + 1n) + 4n < 50n * A &&
  delta < 16n * B + 2n * d + 24n && 16n * B + 2n * d + 24n < 3n * delta &&
  3n * delta > 2n * (4n * B + 4n) + d + 4n && 4n * B + d + 40n < delta);
pass('remote deficit 2k <= 25A', 2n * (12n * A + 4n * q + 2n) <= 25n * A);
pass('stage-zero spare calls and whole seed trial search', ratio32gt(17n * q) &&
  P0gt(50n * A + 11n) &&
  ratio32gt(q * (50n * A + seedTrials * (5n * d0 + 1n) + 26n)));
pass('guarded erasure, relaxation packing and two-sided attempts',
  P0gt(2n * (2n * B + d + 19n)) && 20n * A - d - 2n > 4n * (4n * B + 4n) &&
  2n * (B - 20n) > B + 30n * q + 40n);
pass('Main idle handles', 2n * A + 2n >= 2n * B);
pass('interior thresholds, wound band and depth',
  16n * B + 2n * d + 25n < 3n * A && 5n * (2n * B + 40n * q + 40n) < A && 3n * A > 5n * delta);
pass('classification core and seed length', 2n * d < q && P0gt(2n * q) &&
  P0gt(24n * A + 11n * q) && 8n * (3n * A + 3n * delta + 2n) + 5n < 100n * A);
pass('component bound', 1000n * d <= 4008n * w &&
  (5n * (4n * d + 12n) + 1n) * (60n * B + 3n * d + 40n) <= 622161n * A &&
  622161n < density);
pass('remote early reach', v > 100n * (w + 135n * B + 10n));
pass('common span, collar and nested test',
  3n * w + 2n * m + 4n + 2n * 608n < d && 608n < m && 2n * m + 3n <= w &&
  M0 >= 2n * m && 2n * m >= m + 3n);
pass('24-site run and all verifier donor inequalities', q - 6n > 24n * (25n * d + 100n) + 23n &&
  q + 1n - 4n * (M + 1n) - 4n > 2n * M + 1n &&
  M - 25n * d - 102n > 4n * d && M - 2n * (3n * d + 12n) > 4n * d);
const earlyAge = (w ** 6n + 6n * q + 20n + d0 - 1n) / d0;
pass('response timing and early reach', d + 4n * q + 11n < 3n * H0 + 1n &&
  2n * d + 9n * q + 40n < 5n * H0 && 2n * d0 + 10n * H0 < w ** 6n && w ** 6n < d1 &&
  3000n * delta < 31n * A && (B + 1n) * (earlyAge + 2n) + d + 8n <= 32n * A + 400n * q);
pass('terminal competitors and inheritance', v > 5n * (10n * density + 500n) * A &&
  w > 100n * (density + 1000n));
pass('transport and centered packet core', P0gt(12n * A + 4n * q) &&
  P0gt(4n * (transport + 10n * A + 10n * q) + 2n * d) &&
  P0gt(2n * (12n * A + 4n * q + transport + 10n * A + 10n * q)));
pass('comparison dates and rear wall', P0gt((40n * dates) / 11n) &&
  24n * v > 100n * (220n * A + 2n * w + 21n) && P0gt(20n * (10n * rearCone + d + 100n)));
pass('end and directed advance', 46n * q + 2n * d + 76n < 47n * q &&
  96n * q + 55n < 97n * q && 97n * q < B && d + q + 42n < 2n * q &&
  d + 4n * (q + 20n) < 5n * q && 5n * q < v && P0gt(50n * v) && P0gt(12n * d0 + 40n * q));
const D = d + 4n * (q + 20n);
pass('Grow floor, early overshoot and strict advance budget',
  P0gt(50n * v) && 100n * v > 18n * v + 2n && 3n * 50n > 2n * 4n &&
  100n * v > 17n * v + D + 2n);
pass('T lower bound and nested dates', P0gt(2n * q) && P0gt(8n * M0 + 40n));
pass('clock polynomial and non-stage-zero coefficient', P0gt(3n * w ** 64n + 8n * w ** 6n + 10n) &&
  21n + 20n * q + 3n * 64n + 10n + 1n <= 22n * q);
pass('Shrink(0) fraction > 17/20', ratio32gt(125n * q) && P0gt(3n));
pass('T envelope including T+2 < 2^(2w)', ratio43gt(4n * d0) && P0gt(22n * q));
pass('service-to-read and both verifier plateaus', 4n * w ** 6n * d0 > w ** 6n &&
  (2n * A + 2n - 2n * B) * H0 > 100n * A + 4n * (M + 1n) && (4n * w ** 6n - 2n) * d0 > 3n * w ** 6n);

console.log('\nActual evaluator, packet, rank width and native alphabet');
const R = BigInt(listing.rows.length), Q = R + 2n, F = BigInt(ISA.flagsDomain);
const S = BigInt(ISA.slots.length), K = BigInt(loadUniversalTable().wordLatches.length);
const blocks = (R + BigInt(ISA.rowsPerQuoteBlock) - 1n) / BigInt(ISA.rowsPerQuoteBlock);
const slots = BigInt(listing.slots.length);
const J = 2n * w + w + 93n + bitLength(Q - 1n) + bitLength(F - 1n) + 2n * bitLength(M) + 2n * K + 2n * (S - 7n);
const tapeDiameter = J + slots + blocks + 2n;
const loopVisits = [2n * w + 9n, 8065n, blocks + 1n].reduce((a, b) => a > b ? a : b);
const evalBound = R * loopVisits * (tapeDiameter + 1n);
const ell0 = 1_280_137_602_005n;
pass('literal and quotation word width', ell0 >= 2n * w + 8n && ell0 >= 8192n);
pass('J+2 <= P0 and right work interval fits', P0gt(J + 2n) && P0gt(2n * tapeDiameter));
pass('actual EVAL <= w^64 and compact time < P0', evalBound <= w ** 64n && P0gt(evalBound));
component('Repetition plan at sample values: total(P0 = 1000, padding 50) = 36*1000 + 37 + 50, and 28*2 >= 37; ' +
  'the count 36 P0 + 37 for every P0 in COSTS.md',
  repetitionPlan(1000n, 50n).total === 36n * 1000n + 37n + 50n && 28n * 2n >= 37n);
component('Positive alphabet factors: Q >= 2, F >= 1, S + 3 + K >= 1; argument for N >= T+1 and the 16 P0 factor in TUPLE.md',
  Q >= 2n && F >= 1n && S + 3n + K >= 1n);
console.log('rows=' + R + ' Q=' + Q + ' F=' + F + ' K=' + K + ' tapeWords=' + S +
  ' allWordFields=' + (S + 3n + K) + ' workspace=' + slots + ' quoteBlocks=' + blocks);
console.log('J <= ' + J + '; compact cells <= ' + (tapeDiameter + 1n) + '; EVAL <= ' + evalBound);

console.log('\nHelper choices, reader and all-window bounds');
console.log('(The lines of this group compare explicit integers and prefactors taken from CONSTANTS-LEDGER.md;');
console.log(' that those prefactors suffice for the lemmas of the paper is an assumption on the tuple, not checked here.)');
const [ds, Ds, Ms, bh, vh, sh] = [36n, 1000n, 1_000_000n, 1_000_100n, 1_000_100n, 4_000_101n];
const [dl, Dl, Ml, mh] = [2_000_214n, 64_006_880n, 64_006_880_000n, 1_280_137_602_001n];
for (const [label, size, decay, exponent] of [['short', ds, Ds, Ms], ['long', dl, Dl, Ml]]) {
  pass(label + ' admission and tree inequalities',
    decay > 12n * size + 10n && exponent > 8n * size && exponent > 100n * (decay + 3n) + 2n * size);
}
pass('helper event exponent and literal slack', 32n * (sh + 1n) - 1n > 128n * (Ms + 2n) &&
  bh > 20n && bh - 7n > Ms + 2n && vh - 8n > Ms + 2n && mh + 1n > 20n * (Ml + 2n) &&
  sh % 2n === 1n && mh % 2n === 1n && ell0 >= mh + 4n);
const roles = 1n + mh * (195n * sh + bh + 2n * vh + 1n);
const lane = roles + 1n, radius = 2n * lane - 1n, n0 = 1_000_000n;
pass('stride and physical radius', lane === 1002373339998272611998n && radius === 2004746679996545223995n);
const reader = compileReader(w, n0);
const work = 16n ** 26n * 3n ** 2n * 2n ** 5n * (1n + 2n * BigInt(Object.keys(reader.rows).length));
pass('reader alphabet and launch cost', work === 6700010058831878201165039200817381376n &&
  reader.launchStates === 21 && 4 * (reader.launchStates - 1) + 2 === 82);
const X = 1n << 100n;
pass('cap and admission test multipliers fit the paint box', P0gt(m + 12n) &&
  8n * w >= 3n * w + 6n && 4n * w > 2n * w);
pass('all-window threshold and paint', n0 >= 1n && 3n * n0 >= 100n && X >= 100n * w &&
  bound2(3n * n0, 2048n * w) && 4n * w * 2n > 3n * w + 6n);
component('Reader-bin arithmetic base cases: 16 mod 8 = 0, 16/2 > 5, 2^4 + 16/8 + 3 < 2^8, 2^100 > 22 + 2*101; ' +
  'correctness and job-time bound in COSTS.md',
  16n % 8n === 0n && 16n / 2n > 5n && (1n << 4n) + 16n / 8n + 3n < 1n << 8n &&
  X > 22n + 2n * 101n);
pass('explicit reader error and reset prefactors', 3n * 11n * 8n * (1n << 89n) < 1n << 98n &&
  3n * 41n * 32n * (1n << 89n) < 1n << 101n &&
  (64n * radius + 1n) * roles * (1n << 110n) < 1n << 270n && X > 2n * 271n);
pass('short and long helper prefactors', sh + 100n * ((sh + 1n) / 2n) + bitLength(9n * mh) < 1n << 40n &&
  9n + bitLength(mh) + 3n * vh < 1n << 40n && (1n << 40n) < X && 3n * mh < X);
pass('admission spacing and nested tests', 17n * X > 101n * (w + 3n) &&
  (bh + 6n - 17n) * X > 101n * (w + 3n) && (1n << 98n) > 100n * (Ds + 3n) &&
  Ds * (1n << 100n) > 100n * (Dl + 3n));
pass('raw flags, cover, balls and count prefactors', X > 16n * (16n + 56n * w) && X > 24n * w + 4n &&
  100n * w > 4n * (8n * w + 11n + 2n * bitLength(w)) &&
  bitLength(bh + 8n) + 101n < X && Ms > 2n * (4n * ds + 2n) && Ml > 2n * (4n * dl + 2n));
component('Slack comparisons 2^100 > 2*271, 2^100 > 4*5, 2^100 > 16*4; their use for the uniform forgetting n0 slack, ' +
  'the nested sum < 1/4 and the ball-chain sum < 1/2 in CONSTANTS-LEDGER.md',
  X > 2n * 271n && X > 4n * 5n && X > 16n * 4n);
console.log('No integer with storage exponential in w was materialized.');
