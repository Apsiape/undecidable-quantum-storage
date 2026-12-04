import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {lane,program,rows,rom,slots,contracts,isa} from './audit.mjs';
import {macroProbe} from './macro-probe.mjs';
import {trials} from './observe.mjs';
const local=macroProbe(slots,contracts,program), samples=[],hands=[];
let seed=0x51a7c0de;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return Math.floor((seed>>>0)/4294967296*n);}
const row=pc=>rows[pc-2];
const oneChange=(n,limit)=>{const x=rnd(limit-1);return x>=n?x+1:x;};
const domains={SET:65536,FLAGS:10368,SEEK:slots.length,LATCH:12,GEOMETRY:42,TAG:7,U_TABLE:3};
function mutation(pc){
 const r=row(pc),choices=[['next',oneChange(r.next,rows.length+2)]];
 if(r.op==='TEST')choices.push(['zero',oneChange(r.zero,rows.length+2)]);
 if(Object.hasOwn(domains,r.op))choices.push(['immediate',oneChange(r.immediate,domains[r.op])]);
 if(['WORD','SET','GEOMETRY','QUOTE','TAG','LATCH','U_TABLE'].includes(r.op))choices.push(['dest',oneChange(r.dest,8)]);
 if(['WORD','QUOTE','TEST','PUBLISH','TAG_OUT','SEEK_WORD','U_TABLE'].includes(r.op))choices.push(['a',oneChange(r.a,8)]);
 if(r.op==='WORD'){
   if(['ADD','AND','OR','XOR','EQ','LT'].includes(r.alu))choices.push(['b',oneChange(r.b,8)]);
   choices.push(['alu',isa.alu[oneChange(isa.alu.indexOf(r.alu),isa.alu.length)]]);
 }
 if(!r.op.startsWith('SEEK'))choices.push(['move',oneChange(r.move,3)]);
 // Include opcode alternatives whose existing operands remain legal (one field only).
 if(r.op==='SEEK'&&r.immediate<10368)choices.push(['op','FLAGS']);
 if(r.op==='SET'&&r.immediate===0)choices.push(['op','QUOTE']);
 if(r.op==='PASS')choices.push(['op','PUBLISH']);
 return choices[rnd(choices.length)];
}
function entry(pc,k,v,description){return {pc,k,old:row(pc)[k],v,description,local:'',whole:''};}
const draw=Array.from({length:rows.length},(_,i)=>i+2);
for(let i=0;i<2048;i++){
 const j=i+rnd(draw.length-i);[draw[i],draw[j]]=[draw[j],draw[i]];
 const pc=draw[i],[k,v]=mutation(pc),m=entry(pc,k,v,'seeded');
 // Use this VM only where every instruction it will interpret is in its semantics.
 if(k!=='move'&&k!=='op'&&!row(pc).move&&['SEEK','SET','WORD','TEST','PASS'].includes(row(pc).op)){
    const clean=local(pc,rows);
    if(!clean){const old=rows[pc-2];rows[pc-2]={...old,[k]:v};
      try{m.local=local(pc,rows);}finally{rows[pc-2]=old;}}
 }
 // No target-PC test and no quotation observation. Select up to three clean
 // tests that reached this executing row. The oracle receives the edited ROM.
 const exercised=trials.positive.get(pc)??[];
 const idx=[0,Math.floor(exercised.length/2),exercised.length-1];
 m.whole=trials.apply(pc,{[k]:v},[...new Set(idx.map(j=>exercised[j]).filter(Boolean))]);
 samples.push(m);
}
const {labels,regions}=program;
function hand(name,pc,k,v,preferred){
 const m=entry(pc,k,v,name);
 assert.notEqual(v,m.old,name);
 const first=trials.byName.get(preferred);
 const cases=[...new Set([first,...(trials.positive.get(pc)??[])].filter(Boolean))];
 m.whole=trials.apply(pc,{[k]:v},cases);
 hands.push(m);
}
const fieldSlot=n=>{const i=slots.indexOf(n);assert(i>=0,n);return i};
hand('Suppress already-halted guard',3510,'next',3511,'old halted valid triple');
hand('Suppress newly-halted guard',3674,'next',3675,'step into halt');
hand('Preserve old bit on a write',3688,'alu','OR','right move crosses seam');
hand('Read blank even on an input stroke',3604,'immediate',0,'plan-35');
hand('Disable seam carry on rightward head motion',3819,'alu','COPY','right move crosses seam');
hand('Move left even at cell zero',3798,'next',3800,'left move clamps');
hand('Do not shift a right-moving head',3815,'alu','COPY','right move crosses seam');
if(lane==='r2'){
 hand('Use equality as locking test',3544,'alu','EQ','strict equality stays');
 hand('Ignore double flips',3534,'alu','XOR','lock copies mask');
 hand('Replace count by zero test',3538,'alu','ZERO','lock copies mask');
 hand('Lock on an empty unary tape',3576,'immediate',fieldSlot('literal.zero'),'lock copies mask');
 hand('Stay in SEARCH on lock',3587,'immediate',0,'lock copies mask');
 hand('Lose the initial one-hot head',3585,'immediate',0,'lock copies mask');
 hand('Leave a nonzero threshold after lock',3591,'immediate',1,'lock copies mask');
 hand('Lose unary carry on overflow',3556,'alu','COPY','carry unary mask');
 hand('Extend mask using XOR',3562,'alu','XOR','strict equality stays');
}
const parsers=Object.entries(regions).filter(([k])=>k.startsWith('parse-packet@')).sort((a,b)=>a[1][0]-b[1][0]);
const [prefix,[begin,end]]=parsers[1],lab=s=>labels[prefix+'.'+s];
hand('Ignore gathered bad bit',begin+6,'next',lab('read'),'gathered rejection');
hand('Treat invalid discriminant as live',lab('readFields')-1,'zero',lab('readFields'),'noncanonical dead');
hand('Allow required X to be empty',lab('present.X')-1,'zero',lab('present.X'),'bad required tag 0');
hand('Accept reserved inner tag',lab('validTag.X')-1,'zero',lab('validTag.X'),'bad required tag 7');
hand('Accept nonzero payload of empty input',lab('present.inputs.0')-1,'next',lab('next.inputs.0'),'empty carries half 1');
hand('Remove successful parser commit',end-11,'immediate',0,'legal tuple');
hand('Dead writer publishes live',labels.deadStop+1,'immediate',1,'missing center');
hand('Live writer publishes empty',labels.deadStop-2,'immediate',0,'legal tuple');
hand('Drop verifier threshold at reset',3086,'alu','EQ','reset at two');
hand('Keep only the old active bit at last shift',3329,'alu','COPY','final shift');
hand('Alias left and central input tag ports',lab('read')+7,'immediate',0,'left discriminant wrong tag');
if(lane==='family'){
 const readWord=(name)=>{const p=slots.indexOf(name);assert(p>=0,name);return p};
 const out=labels.serialize;
 hand('Use out-of-body start at publication',out,'immediate',readWord('literal.one'),'legal tuple');
 hand('Skip first geometry load',2,'next',3333,'legal tuple');
 hand('Toggle other bits when clearing the old symbol plane',3688,'alu','XOR','right move crosses seam');
}
if(lane==='r1'){
 const [key]=Object.entries(regions).find(([k,[a]])=>k.startsWith('parse-bits@')&&a>begin);
 hand('Admit legacy tag on a low-bit digit',labels[key+'.checkDigit']-1,'zero',labels[key+'.checkDigit'],'obsolete digit');
 hand('Accept any nonzero scalar payload',labels[key+'.addBit']-1,'zero',labels[key+'.addBit'],'scalar two');
}
for(const [name,items] of [['random',samples],['hand',hands]]){
 const where=new URL('results/mutations-'+lane+'-'+name+'.tsv',import.meta.url);
 const columns=['pc','k','old','v','description','local','whole'];
 writeFileSync(where,[columns.join('\t'),...items.map(m=>columns.map(k=>m[k]).join('\t'))].join('\n')+'\n');
 const n=f=>items.filter(f).length;
 console.log(lane,name,JSON.stringify({n:items.length,local:n(x=>x.local),whole:n(x=>x.whole),either:n(x=>x.local||x.whole),unclassified:n(x=>!x.local&&!x.whole)}));
}
