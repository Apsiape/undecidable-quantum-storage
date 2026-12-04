import assert from 'node:assert/strict';
import { compileReader } from './receiver-machine.mjs';
import { repetitionPlan } from './native-machine.mjs';

const w = 10_000_000_000n, n0 = 1_000_000n;
const q = w ** 2n, A = w ** 3n, B = 128n * q, v = w ** 4n;
const d = 4n * w + 8n, M = 128n * d, H0 = 2n * q + 2n, d0 = (2n * A + 4n) * H0;
const bitlength = x => BigInt(x.toString(2).length);
function pass(name, ok) {
  assert.ok(ok, name);
  console.log('holds:', name);
}
const receiver = compileReader(w, n0);
const states = BigInt(Object.keys(receiver.rows).length);
const work = (16n ** 26n) * 3n ** 2n * (2n ** 5n) * (1n + 2n * states);
pass('receiver head states and work alphabet', states === 573n && work === 6700010058831878201165039200817381376n);
console.log('S_work =', work.toString());
const sh = 4_000_101n, bh = 1_000_100n, vh = 1_000_100n, mh = 1_280_137_602_001n;
const roles = 1n + mh * (195n * sh + bh + 2n * vh + 1n);
pass('physical stride and range', roles + 1n === 1002373339998272611998n &&
  2n * (roles + 1n) - 1n === 2004746679996545223995n);

pass('receiver all-window threshold x >= 2^100', 3n * n0 >= 100n);
pass('reader paint margin from Appendix A', 3n * n0 >= bitlength(2048n * w));
pass('reader time base of interval induction at h=100', (1n << 100n) > 22n + 2n * 101n);
pass('reader time induction increments', 1n << 100n > 2n);
pass('launch bits and head-transition count', receiver.launchStates === 21 && 4 * (receiver.launchStates - 1) + 2 === 82);

const symbolicPlan = repetitionPlan(1n, 0n);
const testPlan = repetitionPlan(1000n, 20n);
pass('outer repetition 36 P0 + 37 plus compact reservation',
  symbolicPlan.total === 73n && testPlan.total === 36057n);
pass('outer repetition fits 64 P0 cycles for all allowed w', 28n * 2n >= 37n);
pass('w^64 shorter than 2^w without materializing either power', 64n * bitlength(w) < w);
pass('non-Shrink(0) clock bound', 22n * q >= 21n + 20n * q + 3n * 64n + 10n + 1n);
pass('stage fraction exponential comparison', w / 2n > bitlength(125n * q));
pass('T < 2^(2w) exponential comparison', w / 3n > bitlength(2n * d0));
pass('verifier no-birth tail exceeds required clean interval', (2n * A + 2n - 2n * B) * H0 > 100n * A + 4n * (M + 1n));
pass('verifier plateaus can be separated by > 3w^6', (4n * w ** 6n + 9n) * d0 > 3n * w ** 6n);
pass('verifier donor inequalities', q + 1n - 4n * (M + 1n) - 4n > 2n * M + 1n &&
  M - 25n * d - 102n > 4n * d && M - 2n * (3n * d + 12n) > 4n * d);
pass('s_c lead before first repetition', 4n * w ** 6n * d0 > w ** 6n);
pass('symbolic geometry uses q = w^2, v = q^2', q * q === v);
console.log('For the completed evaluator and final alphabet factors run check-tuple.mjs.');

