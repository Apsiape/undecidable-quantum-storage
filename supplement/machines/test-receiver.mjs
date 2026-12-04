import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { compileReader, runReader, blankCell, literalValue, proposeReceiver } from './receiver-machine.mjs';

let checks = 0;
function same(actual, expected) { assert.deepEqual(actual, expected); checks++; }
function section(title, test) {
  const before = checks;
  test();
  console.log('PASS', title, '(' + (checks - before) + ' assertions)');
}
let seed = 94141;
function rand(n) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % n;
}
const bi = BigInt;

section('compiled receiver rows reproduce the trial table and all targets exist', () => {
  const compiled = compileReader(10000000000n, 1000000n);
  same(compiled, JSON.parse(readFileSync(new URL('./selector/LISTINGS/receiver.rows.json', import.meta.url))));
  for (const row of Object.values(compiled.rows)) {
    for (const field of ['next', 'target', 'yes', 'no', 'abort', 'overflow', 'more']) {
      if (field in row) same(Object.hasOwn(compiled.rows, row[field]), true);
    }
    for (const field of ['targets', 'ids']) {
      for (const target of row[field] ?? []) same(Object.hasOwn(compiled.rows, target), true);
    }
  }
});

function directBin(L, n0) {
  const length = bi(L);
  if (length < 1n) return null;
  for (let n = 0; n < 8; n++) {
    const A = 8n ** bi(n + n0);
    if (A > bi((length ** 3n).toString(2).length - 1)) return null;
    if (length <= (1n << (2n * A))) return n;
  }
  throw new Error('oracle range');
}
function directStripe(pattern, k, radius, period) {
  return pattern.map((_, i) => {
    for (let d = 0; d <= radius && i - d - k >= 0; d++) {
      const end = i - d;
      if (pattern[end - k] === 1 && pattern.slice(end - k + 1, end + 1).every(x => x === 0)) {
        return Math.floor(d / period) % 2;
      }
    }
    return 0;
  });
}
section('receiver bin decision, stripe parity and exact range on full head runs', () => {
  const table = compileReader(3, 1);
  for (let length = 0; length <= 46; length++) {
    const patterns = length < 15 ? [
      Array(length).fill(0), Array(length).fill(1), Array.from({ length }, (_, i) => i % 3 === 0 ? 1 : 0),
    ] : [Array.from({ length }, () => (rand(137) > 60 ? 1 : 0))];
    for (const pattern of patterns) {
      const result = runReader(table, pattern);
      const n = directBin(length, 1);
      same(result.head, null);
      same(Boolean(result.cells[0]?.binReady), n !== null);
      if (n === null) {
        same(result.cells.map(x => x.display), Array(length).fill(null));
      } else {
        const A = 8 ** (n + 1);
        same(literalValue(result.cells, 'n'), bi(n));
        same(result.cells.map(x => x.display), directStripe(pattern, A / 8, 2 ** (A / 4), 40 ** n));
        same(result.rounds <= 2 ** 15 * length * length * (length.toString(2).length + 1) ** 2, true);
      }
    }
  }
  const L = 70;
  const pattern = Array.from({ length: L }, (_, i) => i === 1 || i === 48 ? 1 : 0);
  const injected = { state: 'stripe_start', digits: { L, k: 2, R: 27, period: 5 } };
  const result = runReader(table, pattern, injected);
  same(result.cells.map(x => x.display), directStripe(pattern, 2, 27, 5));
  const pow = runReader(table, pattern, { state: 'period_start',
    digits: { L, n: 1, k: 2, R: 64 } });
  same(pow.cells.map(x => x.display), directStripe(pattern, 2, 64, 40));
  const capped = runReader(compileReader(10000000000n, 1), pattern,
    { state: 'period_start', digits: { L, n: 2, k: 2, R: 64 } });
  same(literalValue(capped.cells, 'period'), bi(L + 1));
  same(capped.cells.map(x => x.display), directStripe(pattern, 2, 64, L + 1));

  const bounds = compileReader(3, 1);
  for (const L of [256, 257, (1 << 21), 2642245, 2642246]) {
    const shortcut = runReader(bounds, Array(40).fill(0),
      { state: 'candidate_start', digits: { L, s: 1, smax: Math.floor(Math.log2((bi(L) ** 3n).toString(2).length - 1) / 3) } });
    const expected = directBin(L, 1);
    same(Boolean(shortcut.cells[0].binReady), expected !== null);
    if (expected !== null) same(literalValue(shortcut.cells, 'n'), bi(expected));
  }
});

section('launch literal, exact out-and-back cadence, and first-site overflow', () => {
  for (const n0 of [1, 2, 3, 17, 1000000]) {
    const table = compileReader(3, n0);
    const expected = [...n0.toString(2)].map(Number);
    const moves = 2 * expected.length + 1;
    const result = runReader(table, Array(expected.length + 1).fill(0), { max: moves });
    same(result.cells.map(x => x.literal), [...expected, null]);
    same(result.rounds, 4 * expected.length + 2);
    same(table.rows[result.head].op, 'mark');
    const stopped = runReader(table, Array(expected.length).fill(0));
    same(stopped.head, null);
    same(stopped.cells[expected.length - 1].literal, null);
  }
});

section('synchronous wall, CLEAN, RUN and display integration', () => {
  const table = compileReader(3, 1);
  const pattern = [1, 0, 1, 0, 0, 0, 0, 0];
  const blankSite = (wall, reference) => ({ wall, mode: false, work: blankCell(), reference });
  let row = [blankSite(true, 0), ...pattern.map(bit => blankSite(false, bit)), blankSite(true, 0)];
  const guard = blankSite(true, 0);
  const hold = { mode: Array(5).fill(false), wall: Array(13).fill(false) };
  function tick(mode = null) {
    row = row.map((site, i, old) => {
      const probes = i === 0 && mode ? { ...hold, mode } : hold;
      return { ...proposeReceiver(table, [old[i - 1] ?? guard, site, old[i + 1] ?? guard],
        site.reference, probes), reference: site.reference };
    });
  }
  row[3].work.digits.L = 9;
  row[3].work.head = { state: 'c1', slow: false };
  for (let i = 0; i < row.length + 2; i++) tick(i === 0 ? [1, 1, 1, 1, 1] : null);
  same(row[3].work, blankCell());
  tick([1, 1, 1, 0, 0]);
  let issued = 0;
  let maxHeads = 0;
  for (let i = 0; i < 9200; i++) {
    tick(i === 29 ? [1, 1, 1, 0, 0] : null);
    const heads = row.filter(x => x.work.head);
    if (heads.some(x => x.work.head.state === 'c1' && !x.work.head.slow)) issued++;
    maxHeads = Math.max(maxHeads, heads.length);
  }
  same(issued, 1);
  same(maxHeads, 1);
  same(row.slice(1, -1).map(x => x.work.display), directStripe(pattern, 1, 4, 1));
  same(row[0].work, blankCell());
  same(row.at(-1).work, blankCell());
});
