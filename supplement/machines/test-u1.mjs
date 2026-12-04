// Direct execution of the listed universal machine U on the unary input 1, the hardwired
// literal of R1. The program coded by 1 is the single instruction (1, 0, 0): increment X and
// jump to instruction 0. At every entry into the interpreter state 'loop' the head must be at
// the origin, the tape must have the register form of LISTINGS/U.md (v7) with N = 1, X = the
// number of completed instructions and every other register zero, and HALT must never occur.
// This is a finite corroboration of the written argument (proofs/R1-LOW-BIT.md, Section 3),
// which rests on the register invariant of U; it is not a proof of nonhalting.
import assert from 'node:assert/strict';
import { encodeCounterProgram, loadUniversalTable, registers, stepUniversal, unaryConfiguration } from './universal-machine.mjs';
const u = loadUniversalTable();
assert.equal(encodeCounterProgram([[1, 0, 0]]), 1n);
const boundaries = Number(process.argv[2] ?? 1200);
const c = unaryConfiguration(1, u);
const contents = () => {
  const s = c.tape.map(x => x ?? u.blank).join('');
  assert.equal(s[0], '@');
  const end = s.indexOf('$');
  assert.ok(end > 0 && /^_*$/.test(s.slice(end + 1)));
  const parts = s.slice(1, end).split('|');
  assert.equal(parts.length, registers.length);
  return Object.fromEntries(parts.map((p, i) => { assert.ok(/^1*$/.test(p)); return [registers[i], p.length]; }));
};
let seen = 0, previous = c.state;
while (seen <= boundaries) {
  stepUniversal(c, u);
  assert.notEqual(c.state, u.halt, 'HALT reached');
  if (c.state === 'loop' && previous !== 'loop') {
    assert.equal(c.head, 0);
    const r = contents();
    assert.deepEqual(r, Object.fromEntries(registers.map(x => [x, x === 'N' ? 1 : x === 'X' ? seen : 0])));
    seen++;
  }
  previous = c.state;
}
console.log('U on unary input 1: ' + boundaries + ' instruction boundaries after the first, ' + c.steps +
  ' transitions; at boundary i the registers are N = 1, X = i, all others 0, head at the origin; no HALT.');
