// Sparse arrays and the host packet readers.
// The packet readers machines/packet-machine.mjs (R1) and machines/selector/packet-machine.mjs
// (R2) validate every letter with an explicit loop, allValid. An earlier form of the readers,
// like the reader of the version 7.0.0 supplement, used Array.prototype.every, which skips
// the vacant indices of a sparse array: a hole in the endpoint padding was accepted and a hole
// in a live body made unpackBody throw. This program checks the shipped readers on those
// inputs and on dense controls, and reproduces the behaviour of the earlier form, which it
// derives in memory from the shipped source by restoring the two every() calls.
// The native rule has one physical symbol per site; the defect concerns the host reader only.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const opt={P0:512n,T:1234n,M:16n,F:10368,K:9,width:8,tapeSlots:8};
for(const [dir,Q] of [['machines',44255],['machines/selector',44392]]){
 const shipped=new URL(dir+'/packet-machine.mjs',import.meta.url);
 const src=readFileSync(shipped,'utf8');
 const body='!allValid(body, start)', whole='!allValid(packet, 0n)';
 assert.equal(src.split(body).length,2,dir+': one guarded body test');
 assert.equal(src.split(whole).length,2,dir+': one guarded packet test');
 const earlier=src.replace(body,'!body.every((letter, i) => valid(start + bi(i), letter))')
   .replace(whole,'!packet.every((letter, i) => valid(bi(i), letter))')
   .replaceAll('import.meta.url',JSON.stringify(shipped.href));
 const earlierURL='data:text/javascript;base64,'+Buffer.from(earlier,'utf8').toString('base64');
 for(const [url,repaired] of [[shipped.href,true],[earlierURL,false]]){
  const {packetCodec}=await import(url);
  const codec=packetCodec({...opt,Q}),live=codec.defaultState();
  const packet=codec.materialize(live),neutral=codec.materialize(null,true);
  const empty={ok:false,value:null};
  // Dense controls: a live packet, the canonical neutral packet, an explicit null letter.
  assert.deepEqual(codec.parse(packet),{ok:true,value:live});
  assert.deepEqual(codec.parse(neutral),{ok:true,value:null});
  const q=packet.slice();q[0]=null;assert.deepEqual(codec.parse(q),empty);
  // A hole in the endpoint padding (position 0) of a live packet.
  const p=packet.slice();delete p[0];assert.equal(p.length,packet.length);
  if(repaired)assert.deepEqual(codec.parse(p),empty);else assert.deepEqual(codec.parse(p),{ok:true,value:live});
  // A hole in the packed live body.
  const b=codec.packBody(live);delete b[1];
  if(repaired)assert.deepEqual(codec.unpackBody(b),empty);else assert.throws(()=>codec.unpackBody(b),TypeError);
 }
 console.log(dir+': shipped reader rejects a hole in the pad and a hole in a live body; dense live, neutral and explicit-null controls unchanged; the earlier every() form accepts the pad hole and throws on the body hole');
}
