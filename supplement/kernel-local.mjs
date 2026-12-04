import assert from 'node:assert/strict';
import {nativeRule} from './v7/proofs/native-rule.mjs';

// Thread the independently recovered IR over an indexed stationary store. A
// missing definition is a failed proof obligation, even if INIT supplied zero.
export function prepare(ops, slots, exitPC=16220) {
  const id=s=>{const i=slots.indexOf(s);assert(i>=0,s);return i};
  const target=new Map(ops.map((x,j)=>[x.pc,j]));
  target.set(exitPC,ops.length);
  const branches=[], reads=[], writes=[], successors=[];
  let actions=ops.map(({pc,out,op,inputs},j)=>{
    const rw=(out??'').split(',').filter(s=>s && s!=='-').map(id);
    const args=inputs.filter(s=>typeof s==='string').map(id);
    reads[j]=args;writes[j]=rw; successors[j]=[j+1];
    const [a,b]=args, [dest]=rw;
    if (op==='GO') {const t=target.get(inputs[0]); successors[j]=[t];return ()=>t;}
    if (op==='BR') {
      const yes=target.get(inputs[1]),no=target.get(inputs[2]);
      successors[j]=[yes,no]; branches.push(j);
      return (s,mask,seen)=>{const flag=s[a]!==0n;if(seen)seen[j]|=flag?1:2;return flag?yes:no};
    }
    if (op==='SET') return s=>{s[dest]=BigInt(inputs[0]);return j+1};
    if (op==='DIVMOD') {
      const [q,r]=out.split(',').map(s=>s==='-'?-1:id(s));
      return s=>{const n=s[a],d=s[b];if(q>=0)s[q]=n/d;if(r>=0)s[r]=n%d;return j+1};
    }
    const fn={COPY:x=>x,NOT:(x,y,m)=>m^x,ZERO:x=>BigInt(!x),LT:(x,y)=>BigInt(x<y),
      EQ:(x,y)=>BigInt(x===y),OR:(x,y)=>x|y,AND:(x,y)=>x&y,XOR:(x,y)=>x^y,
      ADD:(x,y,m)=>(x+y)&m,SUB:(x,y,m)=>(x-y)&m,SHL:(x,y,m)=>(x<<1n)&m,SHR:x=>x>>1n}[op];
    assert(fn,op);
    return (s,m)=>{s[dest]=fn(s[a],s[b],m);return j+1};
  });
  const defined=[new Set(slots.map((s,i)=>/^(left|center|right|geometry)\./.test(s)?i:-1).filter(i=>i>=0))];
  const missing=[];
  for(let j=0;j<ops.length;j++) {
    if (!defined[j]) continue;
    for(const a of reads[j]) if(!defined[j].has(a))missing.push([ops[j].pc,slots[a]]);
    const after=new Set([...defined[j],...writes[j]]);
    for(const k of successors[j]) {
      assert(k>j && k<=ops.length,'non-forward or invalid edge at '+ops[j].pc);
      defined[k]=defined[k]?new Set([...defined[k]].filter(i=>after.has(i))):new Set(after);
    }
  }
  for(const key of ['kind','tau','address','cn','temp','active','leftLane','rightLane','fromLeft','fromRight']) {
    const s='out.'+key;if(!defined[ops.length].has(id(s)))missing.push([exitPC,s]);
  }
  const samples=slots.map(s=>s.startsWith('out.')?s.slice(4):s==='bond.strictLeft'?'strictLeft':s==='bond.strictRight'?'strictRight':null);
  const outs=Object.fromEntries(samples.flatMap((s,i)=>s?[[s,i]]:[]));
  return {missing,branches,check(test,visits,arms) {
    const s=test.store.slice();
    for(let j=0;j<actions.length;) {if(visits)visits[j]++;j=actions[j](s,test.mask,arms);}
    for(const [k,want] of Object.entries(test.want)) {
      const actual=k==='repeating'?BigInt(s[outs.op]===11n):s[outs[k]];
      if(actual!==want)return k+' expected '+want+' got '+actual;
    }
    return null;
  }};
}

// The clocks of this semantic test. geometry-literals.mjs checks that geometry() returns the
// formulas of GEOMETRY-LITERALS.md at each of them, so the test supplies the right literals.
export const kernelClocks=[
  ['kernel test, width 32',[9n,512n,3n,10n,2n,8n,2n,5n,1000n]],
  ['kernel test, width 8192',[12n,4096n,2n,8n,1n,16n,1n,3n,24000000n]],
  ['kernel test, width 128',[9n,512n,3n,10n,2n,8n,(1n<<48n)+9n,5n,1000n]],
  ['kernel small grid',[1n,2n,1n,1n,1n,1n,1n,1n,1n]]];
export function geometry(w,P0,q,A,B,v,d,J0,E) {
  const P=5n*P0,M=128n*d,H0=2n*q+2n,d0=(2n*A+4n)*H0,C=64n*P0+E;
  const G=7n*P/(5n*v),s0=3n*v*G*d0,endShrink0=s0+q*J0*d0,endShrink1=endShrink0+2n*P*q*d0;
  const sc=endShrink1+2n*P*q*d0,firstRepeat=sc/d0+4n*w**6n;
  const verifyStart=(firstRepeat+3n*C+2n*P)*d0, T=verifyStart+(4n*w**6n+10n)*d0;
  const bias=11n*P/10n;
  return {w,P0,P,q,A,B,v,d,J0,C,M,H0,d0,G,s0,sc,firstRepeat,verifyStart,T,endShrink0,endShrink1,
    bias,ordinaryEnd:bias+P,addrEnd:16n*P0,residueShift:(P-bias%P)%P,wrapMiddle:bias+P/2n,
    threshold:4n*d,growStride:3n*v,growAttackEnd:2n*v};
}

export function *cases(slots) {
  const geos=[
    [geometry(...kernelClocks[0][1]),32n],
    [geometry(...kernelClocks[1][1]),8192n],
    [geometry(...kernelClocks[2][1]),128n]];
  let seed=0x7b11c0de;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
  const choose=xs=>xs[rand(xs.length)];
  const names=['left','center','right'];
  for(const [g,width] of geos) {
    const {P,T,M,d,A,B,q,v,H0,d0,s0,sc,C,verifyStart:V}=g;
    const times=new Set(), main=k=>(k+1n)*d0-1n;
    const add=t=>{if(0n<=t && t<T)times.add(t)};
    const cycles=[0n,1n,2n*v-1n,2n*v,3n*v-1n,3n*v,s0/d0-1n,s0/d0,
      g.endShrink0/d0,g.endShrink1/d0,sc/d0,g.firstRepeat,T/d0-1n];
    for(let i=0n;i<3n;i++) cycles.push(g.firstRepeat+i*(C+P),g.firstRepeat+i*(C+P)+C);
    for(const k of cycles) {
      for(const off of [-q,-1n,0n,1n,q-1n,q])add(main(k+off));
      for(const h of [0n,1n,B,B+1n,2n*B,2n*B+1n,2n*A+3n])
        for(const f of [0n,1n,q,q+1n,2n*q,2n*q+1n])add(k*d0+h*H0+f);
    }
    for(const n of [V-1n,V,V+1n,V+2n,V+M,V+M+1n,V+M+2n,T-1n])add(n);
    const bounds=[-g.bias,-g.bias+1n,-2n,-1n,0n,1n,P-2n,P-1n,P,P+1n,21n*P/10n-1n];
    for(const a of [P/2n,3n*A,6n*A,P-1n-3n*A,P-1n-6n*A])bounds.push(a-1n,a,a+1n);
    const regs=['tau','cn','temp','active','leftLane','rightLane','fromLeft','fromRight','liveOutputs'];
    const counts=[0n,1n,4n*d-1n,4n*d,4n*d+1n,M-1n,M];
    const masks=(1n<<width)-1n, base=slots.map(s=>s.startsWith('geometry.')?g[s.slice(9)]??0n:0n);
    const idx=names.map(name=>Object.fromEntries(['live','address',...regs].map(k=>[k,slots.indexOf(name+'.'+k)])));
    function site(pi,tau) {
      if (pi < -g.bias || pi>=21n*P/10n)return null;
      const flag=()=>BigInt(rand(2));
      return {pi,tau,cn:flag(),temp:flag(),active:flag(),leftLane:flag(),rightLane:flag(),
        fromLeft:choose(counts),fromRight:choose(counts),liveOutputs:BigInt(rand(4))};
    }
    let index=0;
    const dates=[...times];
    for(const tau of dates)for(let variant=0;variant<72;variant++) {
      const pi=choose(bounds), tick=()=>choose(dates);
      const nbor=dx=>choose([null,site(pi+dx,tau),site(pi+dx,tau),site(pi+dx+P,tau),
        site(pi+dx-P,tau),site(choose(bounds),tau),site(choose(bounds),tick())]);
      const triple=[nbor(-1n),variant%4===0?null:site(pi,tau),nbor(1n)];
      if(variant%4===0) {triple[(variant%8===0)?0:2]=site(pi,tau);}
      if(tau===s0+q*d0-1n && variant===1) {
        triple[0]=null;triple[1]=site(1n,tau);triple[2]=site(2n,tau);
      }
      const store=base.slice();
      triple.forEach((x,j)=>{if(!x)return;const m=idx[j];store[m.live]=1n;store[m.address]=x.pi+g.bias;
        for(const k of regs)store[m[k]]=x[k];});
      yield {id:width+'/'+index++,store,mask:masks,want:nativeRule(g,triple),triple};
    }
  }
}

// Deliberately tiny, non-production structural geometry. Cover a finite
// Cartesian product of all ages, signed addresses and three center/bid roles.
function checkSmallGrid(machine,slots) {
  const g=geometry(...kernelClocks[3][1]);
  const mask=(1n<<32n)-1n,base=slots.map(s=>s.startsWith('geometry.')?g[s.slice(9)]??0n:0n);
  const idx=new Map(slots.map((s,i)=>[s,i]));
  const blob=(tau,pi)=>pi < -g.bias || pi>=21n*g.P/10n ? null : {tau,pi,
    cn:tau&1n,temp:pi&1n,active:(tau+pi)&1n,rightLane:1n,leftLane:1n,
    fromLeft:g.M,fromRight:4n*g.d,liveOutputs:(tau+pi)&3n};
  const fields=['tau','cn','temp','active','rightLane','leftLane','fromLeft','fromRight','liveOutputs'];
  const loc=['left','center','right'].map(s=>Object.fromEntries([...fields,'address','live'].map(k=>[k,idx.get(s+'.'+k)])));
  let runs=0;
  for(let t=0n;t<g.T;t++)for(let p=-g.bias;p<21n*g.P/10n;p++) {
    const c=blob(t,p),l=blob(t,p-1n),r=blob(t,p+1n);
    for(const triple of [[l,c,r],[c,null,null],[null,null,c]]) {
      const store=base.slice();
      triple.forEach((site,i)=>{
        if(!site)return;const a=loc[i];store[a.live]=1n;store[a.address]=site.pi+g.bias;
        for(const f of fields)store[a[f]]=site[f];
      });
      const diff=machine.check({store,mask,want:nativeRule(g,triple)});
      assert(!diff,'grid t='+t+' p='+p+' '+diff);runs++;
    }
  }
  console.log('Exhaustive small grid: '+g.T+' ages x '+16n*g.P0+' addresses x 3 roles = '+runs+'; other fields fixed functions of age/address.');
}

export function runKernel(ops,slots,mutants=[],exitPC=16220) {
  const machine=prepare(ops,slots,exitPC);assert.deepEqual(machine.missing,[]);
  const visits=new Uint32Array(ops.length),arms=new Uint8Array(ops.length),counts=new Map();
  let active=mutants.map(m=>({...m,machine:prepare(m.ops,slots,exitPC)}));
  const reports=new Map(),dirtyResults=new Map();
  const internal=slots.flatMap((s,i)=>/^(left|center|right|geometry)\./.test(s)?[]:[i]);
  for(const test of cases(slots)) {
    const w=test.id.split('/')[0];counts.set(w,1+(counts.get(w)??0));
    const diff=machine.check(test,visits,arms);
    assert(!diff,'clean kernel case '+test.id+' '+diff);
    let dirty;
    active=active.filter(m=>{
      const bad=m.machine.check(test);
      if(bad)reports.set(m.id,{reason:'rule output',case:test.id,detail:bad});
      if(!bad && !dirtyResults.has(m.id) && m.machine.missing.length) {
        if(!dirty) {
          dirty={...test,store:test.store.slice()};
          for(const i of internal)dirty.store[i]=1n;
          assert.equal(machine.check(dirty),null,'control with dirty temporary storage');
        }
        const fail=m.machine.check(dirty);
        if(fail)dirtyResults.set(m.id,{reason:'scratch-dependent output',case:test.id,detail:'initial private words 1: '+fail});
      }
      return !bad;
    });
  }
  for(const m of active) {
    const miss=m.machine.missing[0];
    reports.set(m.id,dirtyResults.get(m.id)??(miss?{reason:'definite assignment',detail:miss.join(' reads ')}:{reason:'survived'}));
  }
  const cold=ops.filter((_,i)=>!visits[i]).map(o=>o.pc);
  const partial=machine.branches.filter(i=>arms[i]!==3).map(i=>ops[i].pc);
  console.log('Structural semantic cases by word width',Object.fromEntries(counts));
  console.log('Operations never executed',cold,'branches missing an arm',partial);
  assert.deepEqual(cold,[754,1344,3011]);assert.deepEqual(partial,[752,1342,3009]);
  if(!mutants.length)checkSmallGrid(machine,slots);
  return reports;
}
