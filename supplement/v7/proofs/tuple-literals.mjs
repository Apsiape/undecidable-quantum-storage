// Values of the geometry literals at the supplement tuple w = 10^10 (GEOMETRY-LITERALS.md).
// Literals that contain P0 = 2^w are reported in closed form; all others exactly.
// The clock bit length t = bitlength(T-1) needs log2 T. T = d0 * X with X = 3^w + R and
// 0 < R < 10^22 * 2^w (all terms of X other than q*floor(3^w/q) are below 2^w * 10^22, and they
// exceed 3^w mod q), so log2 T = L + eps with L = log2 d0 + w log2 3 and 0 < eps < 10^(-10^9).
// L is computed in fixed point with 2^-400 resolution (atanh series in BigInt); if its fractional
// part is farther than 2^-200 from 0 and 1, then floor(log2(T-1)) = floor(L), so t = floor(L)+1.
// A second computation with 120-digit decimal logarithms (Python) gave the same t.
import assert from 'node:assert/strict';
import { literalFormulas, bitlength } from './geometry-literals.mjs';
const S = 400n, ONE = 1n << S;
function atanh(p, q) {           // atanh(p/q) * 2^S, 0 < p/q <= 1/3
  let sum = 0n, num = p, den = q;
  for (let k = 1n; ; k += 2n) {
    const term = (num << S) / (den * k);
    if (term === 0n) return sum;
    sum += term; num *= p * p; den *= q * q;
  }
}
const ln2 = 2n * atanh(1n, 3n), ln3over2 = 2n * atanh(1n, 5n);
const log2of3 = ONE + (ln3over2 << S) / ln2;            // 1 + ln(3/2)/ln 2
const w = 10n ** 10n, q = w * w, A = w ** 3n, d = 4n * w + 8n, M = 128n * d;
const d0 = (2n * A + 4n) * (2n * q + 2n);
const b = bitlength(d0) - 1n;                             // d0 = 2^b * y, 1 <= y < 2
const lnY = 2n * atanh(d0 - (1n << b), d0 + (1n << b));
const L = (b << S) + (lnY << S) / ln2 + w * log2of3;     // log2 d0 + w log2 3, scaled
const floorL = L >> S, frac = L - (floorL << S);
assert.ok(frac > (1n << 200n) && ONE - frac > (1n << 200n), 'fractional part too close to an integer');
const t = floorL + 1n;
const a = bitlength(M), J = t + w + 143n + 2n * a;
assert.equal(J, 1n + t + (w + 4n) + 60n + 40n + 8n + bitlength(44391n) + bitlength(10367n) + 2n * a);
const ceilHalf = (J + 1n) / 2n;
const fracDigits = (frac * 10n ** 12n) >> S;
console.log('Tuple w = 10^10. Exact values of the literals without P0 = 2^w; closed forms for the others.');
console.log('log2 d0 + w log2 3 = ' + floorL + '.' + String(fracDigits).padStart(12, '0') + '...');
// Check the small literals against literalFormulas at a base where P0 is replaced by a stand-in:
// the formulas for these names do not involve P0 (asserted by evaluating with two stand-ins).
const fixed = { U_initial: 0n, U_halt: 12n };
const small = ['q', 'A', 'B', 'H0', 'd0', 'M', 'threshold', 'growStride', 'growAttackEnd', 'headBits', 'flagsBits',
  'counterBits', 'Q', 'F', 'quoteBytes', 'w', 'quoteBlocks', 'evaluatorSteps'];
const fake = P0 => literalFormulas({ w, P0, q, A, B: 128n * q, v: w ** 4n, d, J0: 1n, E: w ** 64n }, fixed);
const [f1, f2] = [fake(1n << 64n), fake(1n << 80n)];
for (const name of small) {
  assert.equal(f1[name], f2[name], name + ' depends on P0');
  console.log(name.padEnd(16), f1[name] === w ** 64n ? '10^640' : String(f1[name]));
}
console.log('addressBits'.padEnd(16), String(w + 4n), '(bitlength of 2^(w+4) - 1)');
console.log('clockBits'.padEnd(16), String(t));
console.log('bodyLength'.padEnd(16), String(J), J <= 3n * w + 229n ? '<= 3w+229' : 'EXCEEDS 3w+229');
console.log('u - start'.padEnd(16), String(ceilHalf), '(start = u - ceil(J/2), since P0 is even)');
console.log('quoteBase - u'.padEnd(16), String(ceilHalf + 1n), '(the packet term exceeds 645)');
console.log('U_initial, U_halt are indices in U.json; the certificate checks them against the listing.');
