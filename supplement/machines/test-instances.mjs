import assert from 'node:assert/strict';
import { structuralRule } from './structural-instance.mjs';
import { selectorRule } from './selector/instance.mjs';
import { makeClock, repetitionPlan } from './native-machine.mjs';
import { encodeCounterProgram } from './universal-machine.mjs';
import { blankCell } from './receiver-machine.mjs';
const clock=makeClock(12,{P0:4096,q:2,A:8,B:1,v:16,d:1,J0:3,evaluatorSteps:24000000});
const r1=structuralRule(clock,8192);
const roles={ w:9n,n0:2n,bh:2n,vh:2n,sh:3n,mh:3n,replicaCount:3n };
const r2=selectorRule(clock,8192,roles);
assert.equal(encodeCounterProgram([[1,0,0]]),1n);
let date=r1.environment.geometry.values.firstRepeat;
for (const item of repetitionPlan(clock.P0,clock.evaluatorSteps).plan) {
  if (item.op==='load') break;
  date+=item.count;
}
const tau=(date+1n)*clock.d0-1n, u=clock.P/2n;
assert.equal(clock.decode(tau).program.op,'load');
const triple=[-1n,0n,1n].map(dx=>({...r1.environment.codec.defaultState(),pi:u+dx,tau,cn:1}));
const one=r1.step(triple);
assert.equal(one.parameter[0],1n);
assert.equal(one.parameter[3],1n);
assert.equal(one.parameter[5],1n);
assert.deepEqual(one.external,[0n,0n,0n]);
const {offsets,work}=r2;
function read(x,field) {
  if (field===0n) return triple[Number(x/offsets.D)+1];
  const role=offsets.assign(field);
  assert.equal(role.kind,'work');
  assert.equal(x,field);
  return work.pack({...blankCell(),display:role.channel===1n ? 0 : 1});
}
const two=r2.proposeField(read,0n,0n);
assert.deepEqual(two.external,[5n,0n,0n]);
assert.deepEqual(two.parameter,[0n,0n,1n,0n,0n,0n,0n,0n,0n]);
function shuttle([a,p,q,b]) { return [p,b,a,q]; }
for(let n=0;n<16;n++) {
  const word=[0,1,2,3].map(i=>(n>>i)&1);
  const [a,p,q,b]=word;
  assert.deepEqual(shuttle(shuttle(word)),[b,q,p,a]);
}
console.log('PASS physical addressed LOAD in both true base instances, including coordinatewise selector displays; all 16 basis words of the two-tick shuttle');
