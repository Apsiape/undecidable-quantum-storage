import assert from 'node:assert/strict';
import { loadUniversalTable as target } from './universal-machine.mjs';
import { loadUniversalTable, makeSelectorTable, packedUniversal, unaryConfiguration, stepUniversal } from './selector/v-machine.mjs';
import { promote } from './evaluator-primitives.mjs';
const u = target(), v = loadUniversalTable(), packed = packedUniversal(v);
assert.deepEqual(v, makeSelectorTable());
function runTo(m, table, goal) {
  const c = unaryConfiguration(m, table);
  while (c.state !== goal && c.steps < 2000000) stepUniversal(c, table);
  assert.equal(c.state, goal);
  return c;
}
const zero = runTo(0,v,'valuation.zero');
const zeroTape = zero.tape.slice(), zeroHead = zero.head;
for (let i = 0; i < 100; i++) stepUniversal(zero, v);
assert.equal(zero.state, 'valuation.zero');
assert.equal(zero.head, zeroHead);
assert.deepEqual(zero.tape, zeroTape);
for (let m=1; m<=128; m++) {
  let n=0;
  for (let a=m; a%2===0; a/=2) n++;
  const a=runTo(m,v,'loop'), b=runTo(n,u,'loop');
  const trim = row => row.join('').replace(/_+$/,'');
  assert.equal(trim(a.tape), trim(b.tape));
  assert.equal(a.head,b.head);
  for (let i=0; i<256; i++) {
    stepUniversal(a,v); stepUniversal(b,u);
    assert.equal(a.state,b.state);
    assert.equal(a.head,b.head);
    assert.equal(trim(a.tape),trim(b.tape));
  }
}
let comparisons=0;
for (const state of v.states) for (const [index, sym] of v.symbols.entries()) {
  const [next, write, movement]=v.rows[state][index];
  for (const pos of [0n,7n]) {
    const head=1n<<pos;
    const planes=Object.fromEntries(packed.symbols.map(s=>[s, s===sym?head:0n]));
    const lambda={mode:'LOCKED', state, head, planes};
    const step=promote(lambda,[0n,0n,0n],8,packed).lambda;
    assert.equal(step.mode,next===v.halt?'halted':'LOCKED');
    assert.equal(step.state,next);
    assert.equal(step.head,1n<<(pos===0n && movement===-1 ? 0n:pos+BigInt(movement)));
    for(const s of packed.symbols) assert.equal(step.planes[s],s===write?head:0n);
    comparisons++;
  }
}
console.log('V table',v.states.length,'states,',5*v.states.length,'rows;',comparisons,'bitplane versus scalar row checks; unary 0 and 128 positive inputs compared at target entry, then 256 steps each.');
