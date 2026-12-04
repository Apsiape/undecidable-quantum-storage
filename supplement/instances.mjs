import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {isDeepStrictEqual as eq} from 'node:util';
import {compactEnvironment as structural} from './machines/compact-evaluator.mjs';
import {compactEnvironment as selector} from './machines/selector/compact-evaluator.mjs';
import {structuralRule} from './machines/structural-instance.mjs';
import {makeClock} from './machines/native-machine.mjs';
import {verifyLowering} from './v7/proofs/receiver-lowering.mjs';

const json = path => JSON.parse(readFileSync(new URL(path,import.meta.url)));
const U=json('machines/LISTINGS/U.json'), V=json('machines/selector/LISTINGS/V.json');
const flagship=json('v7/LISTINGS/U.json');
assert.deepEqual(U,flagship);
const base=json('v7/LISTINGS/compact-evaluator.json');
const r1=json('machines/LISTINGS/compact-evaluator.json'), r2=json('machines/selector/LISTINGS/compact-evaluator.json');
assert.deepEqual(r2,base);
assert.deepEqual(r1.slots,base.slots);
const relocate=pc=>pc===base.labels.compactResult?r1.labels.compactResult:pc;
for(let pc=3;pc<=3330;pc++){
 const r={...base.rows[pc-2]};
 for(const k of ['next','zero'])if(Object.hasOwn(r,k))r[k]=relocate(r[k]);
 assert.deepEqual(r,r1.rows[pc-2],'kernel '+pc);
}
for(const f of ['control','verifier','repetition','typed-tape']){
 assert.deepEqual(json('machines/LISTINGS/'+f+'.json'),json('v7/LISTINGS/'+f+'.json'));
}
for(const f of ['typed-tape','structural-tape','represented-tape','physical-rule','repetition-machine','receiver-machine','receiver-replicas','universal-machine']){
 const code=p=>readFileSync(new URL(p+'/'+f+'.mjs',import.meta.url),'utf8').replaceAll('\r\n','\n').trimEnd();
 assert.equal(code('machines'),code('v7'),f);
}
const shape=json('v7/LISTINGS/serializer.json');
assert.deepEqual(json('machines/selector/LISTINGS/serializer.json'),shape);
assert.deepEqual(json('machines/LISTINGS/serializer.json').fields,shape.fields);
const recv=json('machines/selector/LISTINGS/receiver.rows.json');
assert.deepEqual(recv,json('v7/LISTINGS/receiver.rows.json'));
assert.deepEqual(json('machines/LISTINGS/receiver.json'),json('v7/LISTINGS/receiver.json'));
assert.equal(recv.n0,'1000000');assert.equal(recv.width,'10000000000');
const graph=verifyLowering(json('machines/LISTINGS/receiver.json'),recv);
assert.equal(graph.states,573);
console.log('Flagship receiver, input U, R2 evaluator, native tables and shared semantics agree. R1 kernel matches every row under result-exit relocation.');

// The valuation program is a separate specification. Every new instruction
// instantiates an old U register operation, including every fallback column.
const commands={
 'valuation':['dec','N','valuation.restore','valuation.zero'],
 'valuation.zero':['jump','valuation.zero'],
 'valuation.restore':['inc','N','valuation.pair'],
 'valuation.pair':['dec','N','valuation.second','valuation.even'],
 'valuation.second':['dec','N','valuation.quotient','valuation.odd'],
 'valuation.quotient':['inc','B','valuation.pair'],
 'valuation.even':['dec','B','valuation.even.bump','valuation.increment'],
 'valuation.even.bump':['inc','N','valuation.even'],
 'valuation.increment':['inc','X','valuation.pair'],
 'valuation.odd':['dec','B','valuation.odd','valuation.answer'],
 'valuation.answer':['dec','X','valuation.answer.bump','loop'],
 'valuation.answer.bump':['inc','N','valuation.answer']
};
assert.deepEqual(V.counterProgram,{...commands,...U.counterProgram});
const expected={...U.rows,'setup.9':U.rows['setup.9'].map(([s,w,d])=>[s==='go.loop'?'go.valuation':s,w,d])};
for(const [key,op] of Object.entries(commands)){
 if(op[0]==='jump'){expected[key]=U.symbols.map(ch=>[op[1],ch,0]);continue;}
 const [tmpl,args]=Object.entries(U.counterProgram).find(([,a])=>a[0]===op[0]&&a[1]===op[1]);
 const names=Object.keys(U.rows).filter(s=>s===tmpl||s.startsWith(tmpl+'.')&&
   /^(seek\.\d+|carry\.(one|bar)|tail|inspect|take|advance|put\.(one|bar|end)|erase)$/.test(s.slice(tmpl.length+1)));
 const rename=s=>{
   if(s==='go.'+args[2])return 'go.'+op[2];
   if(args[3]!==undefined&&s==='go.'+args[3])return 'go.'+op[3];
   if(args[3]!==undefined&&s===args[3])return op[3];
   return names.includes(s)?key+s.slice(tmpl.length):s;
 };
 for(const name of names)expected[key+name.slice(tmpl.length)]=U.rows[name].map(([s,w,d])=>[rename(s),w,d]);
}
for(const target of new Set(['valuation',...Object.values(commands).flatMap(a=>a[0]==='jump'?[]:a.slice(2))])){
 expected['go.'+target]=U.rows['go.loop'].map(([s,w,d])=>[s==='go.loop'?'go.'+target:s==='loop'?target:s,w,d]);
}
assert.deepEqual(V.rows,expected);
assert.equal(new Set(V.states).size,V.states.length);
assert.deepEqual([...V.states].sort(),Object.keys(expected).sort());

const clock=makeClock(12,{P0:4096,q:2,A:8,B:1,v:16,d:1,J0:3,evaluatorSteps:24000000});
for(const [table,env] of [[U,structural(clock,8192)],[V,selector(clock,8192)]]){
 const state=new Map(table.states.map((s,i)=>[s,BigInt(i)]));
 assert.deepEqual(table.symbols,['_','1','|','$','@']);
 for(const [s,entries] of Object.entries(table.rows))for(const [j,[next,write,dx]] of entries.entries()){
   const a=state.get(s)*5n+BigInt(j),lookup=env.machine.uLookup;
   assert.deepEqual([lookup(a,0),lookup(a,1),lookup(a,2)],
      [state.get(next),BigInt(table.symbols.indexOf(write)),dx===-1?1n:dx===1?2n:0n]);
 }
 assert.equal(env.machine.uLookup(BigInt(table.states.length)*5n,0),0n);
 console.log(table===U?'U':'V',table.states.length*5,'transition triples and immutable lookup columns matched.');
}
assert.deepEqual(structuralRule(clock,8192).environment.parameterWords,[1n,0n,0n,1n,0n,1n,0n,0n,0n]);
console.log('R1 true base literal is LOCKED U(1).');
export {U,V,flagship,expected};
