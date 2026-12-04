// Independent functional calls: start with arbitrary stationary inputs and
// moving words. Execute the candidate body, then compare its stationary frame,
// destination, final head position and continuation with the specified call.
const MASK=(1n<<8192n)-1n;
function alu(op,a,b) {
 switch(op) {
  case 'COPY':return a;case 'ADD':return (a+b)&MASK;case 'AND':return a&b;case 'OR':return a|b;
  case 'XOR':return a^b;case 'NOT':return MASK^a;case 'EQ':return BigInt(a===b);
  case 'LT':return BigInt(a<b);case 'SHL':return (a<<1n)&MASK;case 'SHR':return a>>1n;
  case 'ZERO':return BigInt(!a);
  case 'POPCOUNT':{let n=0n;while(a){a&=a-1n;n++;}return n;}
  default:throw Error(op);
 }
}
export function macroProbe(slots,contracts,program) {
 const idx=new Map(slots.map((s,i)=>[s,i])), one=idx.get('literal.one'),scratch=idx.get('subtract.complement');
 const images=Object.entries(program.regions).filter(([k])=>k.startsWith('old-head-intent@')).map(([,r])=>r).sort((a,b)=>a[0]-b[0]);
 function get(pc) {
  const i=images.findIndex(([a,b])=>a<=pc&&pc<=b);
  if(i<1)return contracts.get(pc);
  const delta=images[i][0]-images[0][0],q=contracts.get(pc-delta);if(!q)return;
  const name=['left','center','right'][i];
  const args=q.args.map((v,k)=>typeof v==='string'?v.replace('compact.tuple.0.','compact.tuple.'+i+'.')
   .replace('compact.pose.0.','compact.pose.'+i+'.').replace('dispatch.left.','dispatch.'+name+'.'):
    typeof v==='number'&&(q.type==='go'||q.type==='branch'&&k>0)?v+delta:v);
  return {...q,first:q.first+delta,last:q.last+delta,args};
 }
 return (pc,rows)=>{
  const c=get(pc);if(!c)return '';
  const index=s=>typeof s==='number'?s:idx.get(s);
  for(let trial=0;trial<20;trial++) {
   const mem=slots.map((_,i)=>trial===0?0n:trial===1?MASK:BigInt(((i+3)*(trial+17)*103)%1009));
   mem[one]=1n;const want=mem.slice();
   const regs=Array.from({length:8},(_,i)=>BigInt(31+i*7+trial));
   const arg=c.args;let p=(73+trial)%slots.length,expectP=p,expectPC=c.last+1;
   const assign=(s,v)=>{expectP=index(s);want[expectP]=v};
   switch(c.type) {
    case 'set':assign(arg[0],BigInt(arg[1]));break;
    case 'word':assign(arg[1],alu(arg[0],mem[index(arg[2])],mem[index(arg[3])]??0n));break;
    case 'sub':want[scratch]=(-mem[index(arg[2])])&MASK;assign(arg[0],(mem[index(arg[1])]-mem[index(arg[2])])&MASK);break;
    case 'branch':expectP=index(arg[0]);expectPC=mem[expectP]?arg[1]:arg[2];break;
    case 'go':expectPC=arg[0];break;
    case 'capture':assign(arg[0],regs[arg[1]]);break;
    default:throw Error(c.type);
   }
   let at=c.first,count=0;
   for(;at>=c.first&&at<=c.last&&count<100;count++) {
    const r=rows[at-2],read=i=>i===7?mem[p]:regs[i];
    const put=(i,v)=>{if(i===7)mem[p]=v;else regs[i]=v};
    let next=r.next;
    if(r.op==='SEEK')p=r.immediate;
    else if(r.op==='WORD')put(r.dest,alu(r.alu,read(r.a),read(r.b)));
    else if(r.op==='SET')put(r.dest,BigInt(r.immediate));
    else if(r.op==='TEST'){if(!read(r.a))next=r.zero;}
    else if(r.op!=='PASS')throw Error('unmodelled macro row '+r.op);
    at=next;
   }
   const diff=want.findIndex((n,i)=>n!==mem[i]);
   const why=count===100?'did not exit':at!==expectPC?'exit '+at+' vs '+expectPC:
      p!==expectP?'head slot '+p+' vs '+expectP:diff>=0?'stationary '+slots[diff]:'';
   if(why)return c.type+' '+c.first+'..'+c.last+' trial '+trial+' '+why;
  }
  return '';
 };
}
