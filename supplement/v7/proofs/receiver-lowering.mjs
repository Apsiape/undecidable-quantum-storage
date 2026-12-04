// Check source continuations AND the reachable finite helper graphs. Entry
// names identify candidates. Every selected row, continuation and helper
// memory value is checked; an unaccounted state is a failure.
import assert from 'node:assert/strict';
export function verifyLowering(source,table) {
 const rows=table.rows, names=Object.keys(rows),visited=new Set(), seq=[];
 const number=id=>Number(id.slice(id.lastIndexOf('_')+1));
 const stem=id=>id.slice(1,id.lastIndexOf('_'));
 const named=(kind,index)=>names.filter(x=>x.startsWith('@'+kind+'_')).sort((a,b)=>number(a)-number(b))[index];
 const mulNames=['mulLoop','mulOdd','mulShift','mulEnd'],lenNames=['lenLoop','lenEnd'];
 let mul=0,len=0;
 function expand(line,site) {
   let [op,...a]=line;
   if(op.endsWith(':')){seq.push({label:op.slice(0,-1),op:'jump',a:['+'],site});[op,...a]=a;}
   if(op==='multiply') {
     const [loop,odd,shift,end]=mulNames.map(n=>named(n,mul));mul++;
     for(const s of [['copy',a[0],'mulA'],['copy',a[1],'mulB'],['clear','product'],
       [loop+':','ifzero','mulB',end],['ifodd','mulB',odd],['jump',shift],
       [odd+':','add','product','mulA'],[shift+':','shr','mulB'],['ifzero','mulB',end],
       ['shl','mulA'],['jump',loop],[end+':','copy','product',a[0]]]) expand(s,site);
   } else if(op==='bitlen') {
     const [loop,end]=lenNames.map(n=>named(n,len));len++;
     for(const s of [['copy',a[0],'tmp'],['clear',a[1]],[loop+':','ifzero','tmp',end],['shr','tmp'],
        ['inc',a[1]],['jump',loop],[end+':','jump','+']])expand(s,site);
   } else seq.push({op,a,site});
 }
 source.program.forEach((line,i)=>expand(line,i+1));
 const ops=new Set(seq.map(x=>x.op));
 const entries=names.filter(id=>id.startsWith('@')&&ops.has(stem(id))).sort((a,b)=>number(a)-number(b));
 let j=0;
 for(const s of seq) {
   s.id=s.label??entries[j++];
   if(!s.label)assert.equal(stem(s.id),s.op,'source line '+s.site);
 }
 const row=id=>{assert(Object.hasOwn(rows,id),id);visited.add(id);return rows[id]};
 const exact=(id,want)=>assert.deepEqual(row(id),want,id);
 const home=(id,target)=>exact(id,{op:'home',target});
 for(const [i,s] of seq.entries()) {
   const {id,op,a:[a,b,c]}=s,next=seq[i+1]?.id,r=row(id);
   if(['clear','copy','shl','shr','inc','dec','add'].includes(op)) {
     exact(id,{op:'jump',next:r.next});let start=r.next;
     if(op==='shr'){const t=row(start);exact(start,{op:'seekRight',next:t.next});start=t.next;}
     const {ids,next:back}=row(start);
     assert.equal(ids.length,['copy','clear'].includes(op)?1:2);
     assert.equal(start,ids[op==='inc'||op==='dec'?1:0]);home(back,next);
     ids.forEach((rid,m)=>exact(rid,{op:'sweep',action:op,dest:op==='copy'?b:a,
       src:op==='copy'?a:op==='add'?b:null,m,ids,next:back,abort:'reject'}));
   } else if(['ifne','ifle','ifgt','ifzero','ifltimm'].includes(op)) {
     const immediate=op==='ifltimm',single=op==='ifzero'||immediate;
     let first=id;if(!immediate){exact(id,{op:'jump',next:r.next});first=r.next;}
     const {ids,targets}=row(first);assert.equal(ids.length,3);assert.equal(targets.length,3);
     const base={op:'compare',a,b:single?null:b,ids,targets};
     if(immediate)exact(id,{...base,m:0,immediate:b});else assert.equal(first,ids[1]);
     for(const sign of [-1,0,1]) {
       exact(ids[sign+1],{...base,m:sign});
       const take={ifne:sign!==0,ifle:sign<=0,ifgt:sign>0,ifzero:sign===0,ifltimm:sign<0}[op];
       home(targets[sign+1],take?(op==='ifzero'?b:c):next);
     }
   } else if(op==='imm') {
     const digits=[...BigInt(b==='w'?table.width:b).toString(16)].reverse();let at=id;
     for(const [k,ch] of digits.entries()) {
       const v=row(at);exact(at,{op:'constant',a,digit:parseInt(ch,16),last:k===digits.length-1,
          more:v.more,next:v.next,overflow:v.overflow});home(v.next,next);home(v.overflow,c??'reject');at=v.more;
     }
     const z=row(at);exact(at,{op:'zeroTail',a,next:z.next});home(z.next,next);
   } else if(['read_literal','read_ref','next','publish'].includes(op)) {
     const targets=r.targets;exact(id,{op:'cursor',action:op==='publish'?'publish'+a:op,targets});
     const dest=op==='publish'?[b]:s.a;
     assert.equal(targets.length,dest.length+(op==='next'?1:0));dest.forEach((v,k)=>home(targets[k],v));
     if(op==='next'){const m=row(targets[2]);exact(targets[2],{op:'mark',next:m.next});home(m.next,a);}
   } else if(op==='ifodd')exact(id,{op,a,yes:b,no:next});
   else if(op==='jump')exact(id,{op,next:a==='+'?next:a});
   else if(op==='mark')exact(id,{op,next:a});
   else if(op==='flip')exact(id,{op,a,next});
   else if(op==='ready')exact(id,{op,next});
   else {assert(['stop','abort'].includes(op));exact(id,{op});}
 }
 const bits=BigInt(table.n0).toString(2);let launch=table.start;
 for(const [i,ch] of [...bits].entries()) {
   const r=row(launch);exact(launch,{op:'launch',bit:Number(ch),next:r.next});launch=r.next;
 }
 home(launch,seq[0].id);assert.equal(visited.size,names.length);
 assert.equal(seq.length,185);
 const totals=new Map();for(const s of seq)totals.set(s.site,(totals.get(s.site)??0)+1);
 return {states:visited.size,sites:seq.length,totals};
}
