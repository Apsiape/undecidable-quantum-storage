// One initialized executing head. Directed static seeks contract pure unit moves.
// Re-quote each mutation. The expected represented transition uses that same
// mutated ROM and quote if a forged head asks for either of them.
import assert from 'node:assert/strict';
import {isDeepStrictEqual as equal} from 'node:util';
import {makeClock} from './machines/native-machine.mjs';
import {ISA, decodeTapeRow, rowBytes} from './machines/typed-tape.mjs';
import {representedStep,guardedSubroutines,repetitionPlan} from './commands.mjs';
import {geometry} from './kernel-local.mjs';
import {literalFormulas,LISTED} from './geometry-local.mjs';
export async function suite(lane,program,bytes,table){
 const lowBit=lane==='r1', toy={P0:4096,q:2,A:8,B:1,v:16,d:1,J0:3,evaluatorSteps:24000000};
 const mod=await import(lowBit?'./machines/compact-evaluator.mjs':lane==='family'?'./v7/compact-evaluator.mjs':'./machines/selector/compact-evaluator.mjs');
 const g={...geometry(12n,4096n,2n,8n,1n,16n,1n,3n,24000000n),lowBit,Q:BigInt(program.rows.length+2),E:24000000n};
 g.total=37n+36n*g.P0+g.E;
 const h=8192,env=mod.compactEnvironment(makeClock(12,toy),h,program,bytes),machine=env.machine,codec=env.codec;
 const mask=machine.wordMask,half=mask+1n,u=Number(g.P/2n),start=Number(2n*g.P0),span=Number(g.P0);
 const rows=program.rows.map(r=>({move:0,a:0,b:0,dest:0,immediate:0,alu:'COPY',zero:0,...r}));
 const rom=Array.from({length:rows.length+2},(_,pc)=>machine.decode(pc));
 const si=s=>BigInt(table.states.indexOf(s)),U_initial=si(table.initial),U_halt=si(table.halt);
 const Urows=table.states.flatMap(s=>table.rows[s].map(([n,w,d])=>[si(n),BigInt(table.symbols.indexOf(w)),d<0?1n:d>0?2n:0n]));
 const values=literalFormulas({...g},{U_initial,U_halt},{...LISTED,rows:BigInt(rows.length)});
 const literals=ISA.geometryNames.map(n=>values[n]);assert.deepEqual(literals,machine.literals);
 const blocks=machine.quoteBlocks.slice();
 const {S,Q,R}=guardedSubroutines({g,h,rom:rows,blocks,literals,Urows,U_initial,U_halt});
 const pos=2n*g.P0+S.start;
 const neutral=Array.from({length:Number(S.J)},(_,i)=>S.neutralLetter(S.start+BigInt(i)));
 function pack(packets) {
   const words=Array.from({length:5},()=>Array(span).fill(0n)),flags=new Uint16Array(span).fill(43);
   for(let j=0;j<Number(S.J);j++){
     const p=Number(S.start)+j;flags[p]=0;
     for(let k=0;k<3;k++){const l=packets[k].letters[j];flags[p]+=(l?.[0]??0)*6**k;words[k][p]=l?.[1]??0n;}
   }
   const bad=packets.reduce((sum,b,i)=>sum+Number(b.invalid)*1296*2**i,0);
   for(let i=0;i<span;i++)flags[i]+=bad;
   return {words,flags};
 }
 function run(packets,latches,pcMut,changed,qblock,qvalue,trace){
   const {words,flags}=pack(packets);
   let p=u-start,pc=program.entry,ticks=0,executed=0;
   const publications=new Set();
   const regs=[0n,0n,0n,0n,0n,0n,0n];
   const get=i=>i<4?words[i][p]:i===7?words[4][p]:regs[i];
   const put=(i,x)=>{if(i<4)words[i][p]=x;else if(i===7)words[4][p]=x;else regs[i]=x;};
   // A lost head or a stationary rejecting head can make no further publication.
   head: while(pc!==0) {
     if(++ticks>24000000)break;
     if(trace)trace.add(pc);
     if(++executed>500000 && pcMut>=0)return 'inconclusive: probe limit';
     const r=pc===pcMut?changed:rom[pc];if(!r)break;
     let next=r.next,dx=r.move;
     switch(r.op) {
       case 'SEEK':case 'SEEK_WORD': {
         const target=r.op==='SEEK'?BigInt(u+r.immediate):get(r.a);
         if(target!==BigInt(start+p)) {
           if(r.op==='SEEK'||[4,5,6].includes(r.a)) {
             if(target<BigInt(start)||target>=BigInt(start+span))break head;
             const dest=Number(target)-start;ticks+=Math.abs(dest-p);p=dest;dx=0;
           } else {dx=target<BigInt(start+p)?-1:1;next=pc;}
         }
         break;
       }
       case 'SET':put(r.dest,BigInt(r.immediate));break;
       case 'WORD':put(r.dest,machine.alu(r.alu,get(r.a),get(r.b)));break;
       case 'TEST':if(!get(r.a))next=r.zero;break;
       case 'FLAGS':flags[p]=r.immediate;break;
       case 'TAG':{const i=r.immediate,pow=i<4?6**i:1296*2**(i-4);put(r.dest,BigInt(Math.floor(flags[p]/pow)%(i<4?6:2)));break;}
       case 'TAG_OUT':{const v=get(r.a);if(v>=6n)break head;
         flags[p]+=216*(Number(v)-Math.floor(flags[p]/216)%6);break;}
       case 'GEOMETRY':put(r.dest,machine.literals[r.immediate]);break;
       case 'LATCH': {
         const j=p-(u-start),i=r.immediate;
         const value=j===0?latches[i]:(j===1&&i<2||j===2&&i===0)?latches[i+j]:0n;
         put(r.dest,value);break;
       }
       case 'PUBLISH':if(get(r.a))publications.add(p);else publications.delete(p);break;
       case 'U_TABLE':put(r.dest,machine.uLookup(get(r.a),r.immediate)&mask);break;
       case 'QUOTE':{const i=get(r.a);put(r.dest,i===BigInt(qblock)?qvalue:machine.quoteBlocks[Number(i)]??0n);break;}
       case 'PASS':break;
       default:throw Error(r.op);
     }
     p+=dx;pc=next;if(p<0||p>=span)break;
   }
   if(!publications.size)return null;
   return Array.from({length:codec.bodyLength},(_,j)=>{
     const i=Number(codec.start)+j,tag=Math.floor(flags[i]/216)%6;return tag?[tag,words[3][i]]:null;
   });
 }

 const cases=[], byName=new Map(),periodPlan=repetitionPlan(g);
 const standard=[0n,0n,0n,1n,0n,0n,1n,U_initial,1n,0n,0n,0n];
 const one={...S.defaults(),X:[3,half+37n],cn:1n,parameter:Array(9).fill(91n)};
 const piAt=BigInt(u);
 function add(name,tau,pi=piAt,patch={},lat=standard,bad=null,side=null){
   const triple=[-1n,0n,1n].map((dx,j)=>({...one,tau,pi:pi+dx,...(j===1?patch:side?.[j]??{})}));
   const packets=triple.map(x=>({invalid:false,letters:S.body(x)}));
   if(bad)bad(packets);const trace=new Set();
   const test={name,lat,packets,trace};cases.push(test);byName.set(name,test);
 }
 let offset=0n;
 for(const [j,t] of periodPlan.entries()){
   const age=(g.firstRepeat+offset+1n)*g.d0-1n;
   const address=t.r?BigInt(t.op==='inject'?t.r.source:t.r.dest)*g.P0+9n:piAt;
   const sample={inputs:[[2,1n],[2,1n],[4,31n]],outputs:[[1,28n],[4,9n],null],Y:[5,30n],mail:[[4,97n],[3,8n]],validationLetter:[[2,1n],[3,87n]],validationBit:[1n,0n],invalid:1n};
   add('plan-'+j,age,address,sample);
   if(t.op==='load'){
     const mk=(z,th,mu=3n)=>[0n,z,0n,0n,mu,th,0n,0n,0n,0n,0n,0n];
     if(lane==='family')for(const n of [0,1,2,3,16,65])add('hardwired unary '+n,age,piAt,{},[0n,0n,0n,1n,0n,0n,1n,U_initial,(1n<<BigInt(n))-1n,0n,0n,0n]);
     add('strict equality stays',age,piAt,{},mk(7n,3n));
     add('lock copies mask',age,piAt,{},mk(7n,2n));
     add('carry unary mask',age,piAt,{},mk(0n,3n,mask));
     add('right move crosses seam',age,piAt,{},[0n,0n,0n,1n,0n,0n,half>>1n,U_initial,0n,0n,0n,0n]);
     add('left move clamps',age,piAt,{},[0n,0n,0n,1n,0n,0n,1n,si('setup.9'),0n,0n,0n,0n]);
   }
   if(t.op==='vote_validate'){
     for(const [name,p,l] of [['scalar one',pos,[2,1n]],['bad scalar high',pos,[2,half]],['bad scalar low',pos,[2,2n]],['bad pad high',2n*g.P0,[1,half]],['bad scalar tag',pos,[3,0n]],['good pad',2n*g.P0,[1,0n]]])
       add(name,age,p,{inputs:[l,l,[4,25n]]});
   }
   if(t.op==='eval'){
      for(const op of ISA.opcodes){
        const pc=rows.findIndex(r=>r.op===op)+2;
        add('represented '+op,age,piAt,{'tape.head':BigInt(pc),'tape.words':[0n,3n,half+3n,7n,piAt+1n,16n,15n,2n],'tape.flags':3897n});
      }
   }
   offset+=t.n;
 }
 add('legal tuple',0n,97n,{fromLeft:g.M,'tape.flags':10367n,'tape.head':g.Q-1n,'tape.words':Array(8).fill(half*half-1n)});
 add('old halted valid triple',0n,97n,{},[0n,0n,0n,2n,0n,0n,0n,0n,0n,0n,0n,0n]);
 add('step into halt',0n,97n,{},[0n,0n,0n,1n,0n,0n,1n,si('setup.0'),1n,0n,0n,0n]);
 add('left donor',2n*g.H0-1n,97n,{},standard,ps=>{ps[1].letters=neutral;ps[2].letters=neutral;});
 add('missing center',0n,97n,{},standard,ps=>{ps[1].letters=neutral;});
 for(const [name,patch] of [['ballot live',{active:1n,outputs:[[3,81n],[3,81n],[4,0n]]}],['ballot dead',{active:0n}]])add(name,g.T-1n,97n,patch);
 add('bad discriminant',0n,97n,{},standard,ps=>{ps[1].letters[0]=lowBit?[2,2n]:[3,1n];});
 add('noncanonical dead',0n,97n,{},standard,ps=>{ps[1].letters[0]=[2,0n];});
 add('gathered rejection',0n,97n,{},standard,ps=>{ps[1].invalid=true;});
 for(const [s,k] of [['stay before verifier',g.verifyStart-1n],['reset at two',g.verifyStart],['final shift',g.verifyStart+1n+g.M]])add(s,k,97n,{outputs:[[1,0n],[4,9n],null],fromLeft:4n*g.d},standard,null,{0:{rightLane:1n}});
 add('left discriminant wrong tag',0n,97n,{},standard,ps=>{ps[0].letters[0]=[5,0n];});
 const xIndex=1+Number(values.clockBits+values.addressBits);
 for (const [name,index,l] of [['wrong X low tag',xIndex+3,[5,3n]],['wrong X high tag',xIndex+4,[4,43n]]])add(name,0n,97n,{},standard,ps=>{ps[1].letters[index]=l;});
 const optional=xIndex+5+2;
 for(const j of [0,1])add('empty carries half '+j,0n,97n,{},standard,ps=>{ps[1].letters[optional+3+j]=[4+j,7n];});
 add('scalar two',0n,97n,{},standard,ps=>{ps[1].letters[1]=[2,2n];});
 add('obsolete digit',0n,97n,{},standard,ps=>{ps[1].letters[1]=[3,0n];});
 for(const code of [0,6,7])add('bad required tag '+code,0n,97n,{},standard,ps=>{for(let b=0;b<3;b++){const v=(code>>b)&1;ps[1].letters[xIndex+b]=lowBit?[2,BigInt(v)]:[2+v,0n];}});
 function expected(t){return representedStep(g,t.packets,t.lat,S,Q,R).body;}
 for(const t of cases){
   const actual=run(t.packets,t.lat,-1,null,-1,0n,t.trace);
   assert(equal(actual,expected(t)),lane+' baseline '+t.name);
 }
 const positive=new Map();
 for(const t of cases)for(const pc of t.trace){if(!positive.has(pc))positive.set(pc,[]);positive.get(pc).push(t);}
 return {cases,positive,byName,apply(pc,override,tests){
    const idx=pc-2, orig=rows[idx], changed={...program.rows[idx],...override};
    const bytes1=Buffer.from(bytes.subarray(16*idx,16*idx+16));
    const fieldAt={op:[0,1],move:[1,1],dest:[2,1],a:[3,1],b:[4,1],alu:[5,1],immediate:[6,2],next:[8,4],zero:[12,4]};
    for(const [key,val] of Object.entries(override)){const [p,len]=fieldAt[key];
      bytes1.writeUIntLE(key==='op'?ISA.opcodes.indexOf(val):key==='alu'?ISA.alu.indexOf(val):val,p,len);}
    const save=bytes.subarray(idx*16,idx*16+16), backup=Buffer.from(save);
    bytes1.copy(save);const decoded=decodeTapeRow(bytes,pc);backup.copy(save);assert(decoded,'illegal mutant '+pc);
    const block=idx>>6,shift=BigInt(128*(idx%64)),was=blocks[block];
    let value=0n;for(let j=15;j>=0;j--)value=(value<<8n)|BigInt(bytes1[j]);
    blocks[block]=(was&~(((1n<<128n)-1n)<<shift))|(value<<shift);
    rows[idx]={...orig,...override};
    try{for(const t of tests){
      const want=expected(t),got=run(t.packets,t.lat,pc,decoded,block,blocks[block]);
      if(got==='inconclusive: probe limit')continue;
      if(!equal(want,got)){
        const difference=typeof got==='string'?got:want===null||got===null?'liveness':'body offset '+got.findIndex((v,j)=>!equal(v,want[j]));
        return t.name+' / '+difference;
      }
    }}finally{blocks[block]=was;rows[idx]=orig;}
    return '';
 }};
}
