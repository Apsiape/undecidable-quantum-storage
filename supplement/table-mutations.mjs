import assert from 'node:assert/strict';
import {readFileSync, writeFileSync} from 'node:fs';
import {isDeepStrictEqual as equal} from 'node:util';
import {U,V,flagship,expected} from './instances.mjs';
import {stepUniversal,unaryConfiguration} from './machines/universal-machine.mjs';
import {stepHead,blankCell,runReader} from './machines/receiver-step-observed.mjs';
import {readerSpec} from './receiver-step-spec.mjs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
assert.equal(read('machines/receiver-step-observed.mjs'),read('machines/receiver-machine.mjs')+'\nexport {stepHead};\n');
let seed;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return Math.floor((seed>>>0)*n/4294967296);}
function other(list,old){let x;do{x=list[rnd(list.length)];}while(x===old);return x;}
function take(pool,i){const j=i+rnd(pool.length-i);[pool[i],pool[j]]=[pool[j],pool[i]];return pool[i];}
function save(label,report){
 writeFileSync(new URL('results/table-'+label+'.tsv',import.meta.url),report.map(r=>r.join('\t')).join('\n')+'\n');
}
for(const [machine,gold,label] of [[U,flagship.rows,'U'],[V,expected,'V']]){
 seed=0xa31b92ef;
 const sites=machine.states.flatMap(s=>machine.symbols.flatMap((symbol,j)=>[0,1,2].map(k=>[s,j,k])));
 const clean=new Map();
 for(const n of [0,1,2,3,4,5,6,8,12,16]){
  const conf=unaryConfiguration(n,machine);
  for(let i=0;i<15000&&conf.state!==machine.halt;i++){
   const key=conf.state+'/'+machine.symbols.indexOf(conf.tape[conf.head]??machine.blank);
   const obs=clean.get(key)??new Set();obs.add(Math.min(conf.head,1));clean.set(key,obs);stepUniversal(conf,machine);
  }
 }
 const report=[['state','letter','column','old','new','local','clean-prefix']],stats={local:0,cleanPrefix:0};
 for(let i=0;i<2048;i++){
  const [s,j,k]=take(sites,i),base=machine.rows[s][j],old=base[k],v=other([machine.states,machine.symbols,[-1,0,1]][k],old);
  // The expected projection comes from a separate table, including on malformed old words.
  const trial=p=>{const cfg={state:s,head:p,tape:['_','_','_'],steps:0};cfg.tape[p]=machine.symbols[j];
   const answer=structuredClone(cfg);if(s!==machine.halt){const [a,b,dx]=gold[s][j];answer.state=a;answer.tape[p]=b;answer.head=Math.max(0,p+dx);answer.steps++;}
   stepUniversal(cfg,machine);return !equal(cfg,answer);};
  assert.equal(trial(1),false);base[k]=v;
  let local,obs;try{local=trial(1);obs=[...(clean.get(s+'/'+j)??[])].some(p=>trial(p));}finally{base[k]=old;}
  stats.local+=+local;stats.cleanPrefix+=+obs;report.push([s,machine.symbols[j],k,old,v,+local,+obs]);
 }
 console.log(label,sites.length,'eligible single-field locations',stats,'of 2048');save(label,report);
}
const rec=JSON.parse(read('machines/selector/LISTINGS/receiver.rows.json'));
const names=Object.keys(rec.rows),tracks=rec.tracks.digits;
const readFields=['next','target','yes','no','abort','overflow','more'];
const candidates=[];seed=0x9a65b872;
// Sample distinct row/field/replacement triples. Scalar targets have 572 alternatives.
// Keep arrays factored and change only one target at a time.
const keys=[];
for(const [id,r] of Object.entries(rec.rows)){
 for(const k of readFields)if(k in r)keys.push([id,k,null,names]);
 for(const k of ['ids','targets'])for(let j=0;j<(r[k]?.length??0);j++)keys.push([id,k,j,names]);
 for(const k of ['a','b','src','dest'])if(r[k]!=null)keys.push([id,k,null,tracks]);
 if('bit' in r)keys.push([id,'bit',null,[0,1]]);
 if('digit' in r)keys.push([id,'digit',null,Array.from({length:16},(_,i)=>i)]);
 if('last' in r)keys.push([id,'last',null,[true,false]]);
 if(r.op==='compare')keys.push([id,'m',null,[-1,0,1]]);
 if(r.op==='sweep'&&r.ids.length===2)keys.push([id,'m',null,[0,1]]);
}
const seen=new Set();while(candidates.length<2048){
 const [id,k,j,possible]=keys[rnd(keys.length)],r=rec.rows[id],old=j===null?r[k]:r[k][j],v=other(possible,old);
 const key=JSON.stringify([id,k,j,v]);if(!seen.has(key)){seen.add(key);candidates.push([id,k,j,old,v]);}
}
const cases=(id,r)=>{
 const ans=[];
 for(let i=0;i<32;i++)for(const [le,re] of [[true,true],[false,true],[true,false],[false,false]]){
 const work=blankCell();for(const [j,t] of tracks.entries())work.digits[t]=i<4?[0,1,8,15][i]:(i*(2*j+1)+j)%16;
 work.head={state:id,slow:false};work.cursor=i%4!==0;work.literal=[null,0,1][i%3];const ref=Boolean(i%2);
 const {st,dx,patch}=readerSpec(id,r,work,le,re,ref);
 ans.push([work,le,re,ref,{state:st,move:dx,patch}]);
 }return ans;
};
const cache=new Map(),out=[['row','field','index','old','new','local']];
let kills=0;
for(const [id,k,j,old,v] of candidates){
 const orig=rec.rows[id];if(!cache.has(id)){
  const inputs=cases(id,orig);for(const [w,l,r,f,e] of inputs)assert.deepEqual(stepHead(rec,w,l,r,f),e);
  cache.set(id,inputs);
 }
 const row={...orig};if(j===null)row[k]=v;else{row[k]=[...row[k]];row[k][j]=v;}
 rec.rows[id]=row;let killed;
 try{killed=cache.get(id).some(([w,l,r,f,e])=>!equal(stepHead(rec,w,l,r,f),e));}finally{rec.rows[id]=orig;}
 kills+=+killed;out.push([id,k,j??'',old,v,+killed]);
}
save('receiver',out);console.log('receiver',candidates.length,'mutants from',keys.length,'locations;',kills,'killed;',2048-kills,'unclassified');
const ref=Array.from({length:24},(_,i)=>+(i===1||i===16));
const display=(bits,k,R,P)=>bits.map((_,i)=>{
 for(let e=i;e>=k&&i-e<=R;e--)if(bits[e-k]===1&&bits.slice(e-k+1,e+1).every(b=>b===0))return Math.floor((i-e)/P)%2;
 return 0;
});
const suffix=()=>runReader(rec,ref,{state:'stripe_start',digits:{L:24,k:2,R:9,period:2},max:60000}).cells.map(c=>c.display);
const expectedDisplay=display(ref,2,9,2);assert.deepEqual(suffix(),expectedDisplay);
const hand=[];function fault(id,k,v,observe,wanted,name){
 assert.deepEqual(observe(),wanted,name+' control');const r=rec.rows[id],old=r[k];r[k]=v;
 try{hand.push([name,id,k,JSON.stringify(old),JSON.stringify(v),+!equal(observe(),wanted)]);}finally{r[k]=old;}
}
let id=names.find(s=>rec.rows[s].action==='publish1');fault(id,'action','publish0',suffix,expectedDisplay,'publish wrong stripe');
id=names.find(s=>rec.rows[s].action==='read_ref');fault(id,'targets',[...rec.rows[id].targets].reverse(),suffix,expectedDisplay,'invert reference');
id=names.find(s=>rec.rows[s].op==='flip');fault(id,'a','seen',suffix,expectedDisplay,'lose parity flip');
id=names.find(s=>rec.rows[s].op==='constant'&&rec.rows[s].a==='anchor');fault(id,'digit',0,suffix,expectedDisplay,'suppress new anchor');
id=names.find(s=>rec.rows[s].op==='constant'&&rec.rows[s].a==='seen');fault(id,'digit',0,suffix,expectedDisplay,'forget reference one');
const launch=()=>runReader(rec,Array(21).fill(0),{max:41}).cells.map(c=>c.literal);
const literal=[...1000000n.toString(2)].map(Number).concat(null);
fault('c2','bit',1-rec.rows.c2.bit,launch,literal,'wrong second offset bit');
fault('c1','next','c_ret',launch,literal,'premature return from launch');
save('receiver-hand',[['fault','row','field','old','new','killed'],...hand]);console.log('receiver planted functional faults',hand.reduce((s,r)=>s+r.at(-1),0),'of',hand.length);
