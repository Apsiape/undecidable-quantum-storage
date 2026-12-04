import assert from 'node:assert/strict';
import { packetCodec } from './packet-machine.mjs';
import { verifierPatch } from './native-machine.mjs';
const wideM=2n**53n+1024n;
for (const width of [8,16]) {
  const spec={P0:512n,T:1234n,M:wideM,Q:44255,F:10368,width,K:9,tapeSlots:8};
  const codec=packetCodec(spec), state=codec.defaultState();
  Object.assign(state,{tau:975n,pi:-224n, X:[3,(1n<<BigInt(width))+7n],
    cn:1, temp:1,fromLeft:2n**53n+1n});
  state['tape.words'][7]=2n**BigInt(2*width)-1n;
  const packet=codec.materialize(state);
  assert.deepEqual(codec.parse(packet),{ok:true,value:state});
  let i=Number(codec.start);
  function readBits(n) {
    let result=0n;
    for(let k=0;k<n;k++) {
      const [tag,word]=packet[i++];
      assert.equal(tag,2);
      assert.ok(word===0n || word===1n);
      result|=word<<BigInt(k);
    }
    return result;
  }
  assert.equal(readBits(1),1n);
  assert.equal(readBits((spec.T-1n).toString(2).length),state.tau);
  assert.equal(readBits((16n*spec.P0-1n).toString(2).length)-11n*5n*spec.P0/10n,state.pi);
  assert.equal(readBits(3),3n);
  assert.deepEqual(packet[i],[4,7n]); assert.deepEqual(packet[i+1],[5,1n]);
  assert.equal(packet[i][1]&1n,state.X[1]&1n);
  for(const j of [0,511]) assert.deepEqual(packet[j],[1,0n]);
  const neutral=codec.materialize(null,true);
  assert.deepEqual(codec.parse(neutral),{ok:true,value:null});
  neutral[Number(codec.start)+1]=[2,1n];
  assert.deepEqual(codec.parse(neutral),{ok:false,value:null});
  const left={...state,pi:1n,rightLane:1};
  const center={...state,pi:2n,fromLeft:2n**53n};
  const counts=verifierPatch(left,center,null,{verifyOp:'shift'},{P:2560n,M:wideM,d:wideM/128n});
  assert.equal(counts.fromLeft,2n**53n+1n);
}
console.log('Two word widths, direct scalar reads, biased address, arbitrary inner tag, low half, both endpoints, neutral canonicality and exact 2^53+1 codec/verifier passed.');
