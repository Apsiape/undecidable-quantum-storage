import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
const { compactProgram } = await moduleOf('compact-evaluator');
const { compileReader, blankCell } = await moduleOf('receiver-machine');
const { physicalOffsets } = await moduleOf('physical-rule');
const { makeWorkEncoding } = await moduleOf('receiver-replicas');
const { makeUniversalTable } = await moduleOf('universal-machine');
const { packetCodec } = await moduleOf('packet-machine');
import {root,moduleOf} from './bundle.mjs';
import {runKernel,kernelClocks,geometry as kernelGeometry} from './kernel-check.mjs';
import {checkGeometryLiterals} from './geometry-literals.mjs';
const bytes = path => readFileSync(new URL(path, root));
const listing = name => JSON.parse(bytes('LISTINGS/' + name + '.json'));
const program = listing('compact-evaluator'), U = listing('U'), rec = listing('receiver.rows');
const ser = listing('serializer'), ctl = listing('control'), rep = listing('repetition');
const isa = listing('typed-tape'), {slots, labels, regions} = program;
const hash = b => createHash('sha256').update(b).digest('hex');
const geom = name => slots.includes('geometry.'+name) ? 'geometry.'+name : 'compact.geometry.'+name;
const replay=false;
// --unpinned: the same computation with every generator-equality comparison (program, U, receiver
// table, assembler interception, ISA) and both SHA-256 pins switched off.
const unpinned=process.argv.includes('--unpinned'), pinsOff=replay||unpinned;
if (!pinsOff) assert.deepEqual(compactProgram(), program);
if (!pinsOff) {
  assert.deepEqual(makeUniversalTable(), U);
  assert.deepEqual(compileReader(10_000_000_000n, 1_000_000n), rec);
}
const hex = bytes('LISTINGS/compact-quote.hex').toString().replace(/\s/g, '');
assert.match(hex,/^(?:[a-f\d]{2})+$/);
const rom = Buffer.from(hex,'hex');
assert.equal(rom.length, 16 * program.rows.length);
assert.equal(new Set(slots).size, 645);
assert.equal(program.rows.length, 44390);
console.log(unpinned?
  'Unpinned run. Generator equality (program, U, receiver, assembler, ISA) and both SHA-256 pins disabled.':
  'Generated evaluator, U and receiver equal shipped listings.');
console.log('ROM SHA256',hash(rom));
for (const name of ['compact-evaluator','structural-tape','represented-tape','typed-tape','native-machine',
  'repetition-machine','packet-machine','receiver-machine','receiver-replicas','physical-rule']) {
  const ref=['native-machine','packet-machine'].includes(name);
  console.log(ref?'Effective reference SHA256':'Source SHA256',name,
    hash(ref?readFileSync(new URL('reference/'+name+'.mjs',import.meta.url)):bytes(name+'.mjs')));
}
// Decode the immutable string independently. Keep all operands, including zeros.
const rows = Array.from({length: program.rows.length}, (_,i) => {
  const r = program.rows[i], pos=16*i;
  const rec = {op:isa.opcodes[rom[pos]], move:rom[pos+1], dest:rom[pos+2], a:rom[pos+3],
    b:rom[pos+4], alu:isa.alu[rom[pos+5]], immediate:rom.readUInt16LE(pos+6),
    next:rom.readUInt32LE(pos+8), zero:rom.readUInt32LE(pos+12)};
  for (const [key,v] of Object.entries(rec)) assert.equal(v,r[key] ?? (key==='alu'?'COPY':0));
  assert.ok(rec.next < program.rows.length+2 && rec.zero < program.rows.length+2);
  assert.ok(rec.move<=2 && rec.dest<8 && rec.a<8 && rec.b<8);
  if (rec.op==='SEEK') assert.ok(rec.immediate<slots.length);
  return rec;
});
const contracts=new Map();
async function verifyDescription(mutating=false) {
const log=(...args)=>{if(!mutating)console.log(...args)};
function at(pc) { assert.ok(pc>=2 && pc<rows.length+2,'pc '+pc); return rows[pc-2]; }
const subset = stem => Object.entries(regions).filter(([k])=>k.startsWith(stem+'@')).sort((a,b)=>a[1][0]-b[1][0]);
const A=4,B=5,R=6,D=7;
const index = name => { const i=slots.indexOf(name); assert.ok(i>=0,name); return i; };
const predecessors = new Map();
for (const [i,r] of rows.entries()) {
  for (const v of new Set([r.next,...(r.op==='TEST'?[r.zero]:[])])) {
    if (!predecessors.has(v)) predecessors.set(v,[]);
    predecessors.get(v).push(i+2);
  }
}
// A cursor matches exact instruction encodings, including default operands and continuations.
// Calls for a field or division instance also check that there are no external jumps into it.
function remember(first,last,type,args) {
  if(mutating || !replay)return;
  const spec={first,last,type,args};
  for(let j=first;j<=last;j++) {
    const old=contracts.get(j);
    if(!old || last-first>=old.last-old.first) contracts.set(j,spec);
  }
}
function cursor(start) {
  let pc=start;
  return {
    get pc(){return pc},
    row(op,opts={}) {
      assert.deepEqual(at(pc), {op,move:0,dest:0,a:0,b:0,alu:'COPY',immediate:0,next:pc+1,zero:0,...opts}, 'pc '+pc);
      pc++;
    },
    seek(reg) { this.row('SEEK',{immediate:typeof reg==='string'?index(reg):reg}); },
    set(reg,v) { const first=pc; this.seek(reg); this.row('SET',{dest:D,immediate:v});remember(first,pc-1,'set',[reg,v]); },
    word(op,out,x,y) {
      const first=pc;
      this.seek(x); this.row('WORD',{dest:A,a:D});
      if(y!==undefined) {this.seek(y); this.row('WORD',{dest:B,a:D});}
      this.seek(out); this.row('WORD',{alu:op,dest:D,a:A,b:B});remember(first,pc-1,'word',[op,out,x,y]);
    },
    sub(out,x,y) {
      const first=pc;
      const scratch='subtract.complement';
      this.word('NOT',scratch,y);
      this.word('ADD',scratch,scratch,'literal.one');
      this.word('ADD',out,x,scratch);remember(first,pc-1,'sub',[out,x,y]);
    },
    branch(reg,yes,no) {const first=pc;this.seek(reg); this.row('TEST',{a:D,next:yes,zero:no});remember(first,pc-1,'branch',[reg,yes,no]);},
    go(next) {const first=pc;this.row('PASS',{next});remember(first,pc-1,'go',[next]);},
    capture(reg,from) {const first=pc;this.seek(reg);this.row('WORD',{dest:D,a:from});remember(first,pc-1,'capture',[reg,from]);},
    dynamic(reg) {this.seek(reg);this.row('WORD',{dest:A,a:D});this.row('SEEK_WORD',{a:A});},
    closed(end) {
      assert.equal(pc,end+1);
      for(let q=start+1;q<=end;q++) for(const pred of predecessors.get(q)??[])
        assert.ok(pred>=start && pred<=end,'outside entry at '+q+' from '+pred);
    }
  };
}
const scope=(pre,key)=>pre+'.'+key, one='literal.one',two='literal.two',zero='literal.zero';
const p=key=>scope('compact.packet',key);
function sample(c,i) {
  c.dynamic(p('ptr')); c.row('TAG',{dest:B,immediate:i});c.row('WORD',{dest:R,a:i});
  c.capture(p('tag'),B);c.capture(p('word'),R);c.word('ADD',p('ptr'),p('ptr'),one);
}
function put(c,tag,word) {
  c.seek(tag);c.row('WORD',{dest:B,a:D});c.seek(word);c.row('WORD',{dest:R,a:D});
  c.dynamic(p('ptr'));c.row('TAG_OUT',{a:B});c.row('WORD',{dest:3,a:R});
  c.word('ADD',p('ptr'),p('ptr'),one);
}
function code(c,reg,n,yes,no) {
  c.set(p('value'),n); c.word('EQ',p('test'),reg,p('value'));c.branch(p('test'),yes,no);
}
const scalarWidths={T:'clockBits','16*P0':'addressBits',Q:'headBits',F:'flagsBits','M+1':'counterBits','2':1};
const sizes={T:geom('T'),'16*P0':geom('addrEnd'),Q:geom('Q'),F:geom('F'),'M+1':'literal.epoch','2':two};
const fields=ser.fields.flatMap(f=>Array.from({length:({S:8,K:9})[f.repeat]??f.repeat??1},(_,i)=>
  ({...f,id:f.repeat?f.name+'.'+i:f.name})));
const banks=['left','center','right'];
function parts(i,f) {
  const stem='compact.tuple.'+i+'.'+f.id;
  const core=banks[i]+'.'+(f.name==='pi'?'address':f.name);
  if(f.type==='scalar') return [i<3 && f.id===f.name && slots.includes(core)?core:stem+'.value'];
  return (f.type==='letter'?['tag','lo','hi']:['lo','hi']).map(k=>stem+'.'+k);
}
function width(c,n) {
  if(typeof n==='string') c.word('COPY',p('left'),geom(n));
  else c.set(p('left'),n);
}
function matchBits(c,bank,dest,n,fail) {
  const start=c.pc, key='parse-bits@'+start;
  const lab=s=>labels[key+'.'+s];
  width(c,n); c.set(dest,0);c.set(p('mask'),1);
  assert.equal(c.pc,lab('loop')); c.branch(p('left'),lab('letter'),lab('end'));
  assert.equal(c.pc,lab('letter'));sample(c,bank);
  c.branch(p('word'),fail,lab('checkTag'));assert.equal(c.pc,lab('checkTag'));
  code(c,p('tag'),2,lab('shift'),lab('nonzero'));assert.equal(c.pc,lab('nonzero'));
  code(c,p('tag'),3,lab('addBit'),fail);assert.equal(c.pc,lab('addBit'));
  c.word('OR',dest,dest,p('mask'));assert.equal(c.pc,lab('shift'));
  c.word('SHL',p('mask'),p('mask'));c.sub(p('left'),p('left'),one);c.go(lab('loop'));
  assert.equal(c.pc,lab('end'));
}
function matchWord(c,bank,regs,fail) {
  for (let j=0;j<2;j++) {
    sample(c,bank);code(c,p('tag'),4+j,c.pc+10,fail);c.word('COPY',regs[j],p('word'));
  }
}
for(const [i,[key,[start,end]]] of subset('parse-packet').entries()) {
  const c=cursor(start),lab=s=>labels[key+'.'+s], bank=banks[i];
  c.set(bank+'.live',0);c.set(bank+'.liveOutputs',0);
  c.seek(0);c.row('TAG',{dest:R,immediate:4+i});c.row('TEST',{a:R,next:lab('fail'),zero:lab('read')});
  assert.equal(c.pc,lab('read')); c.word('COPY',p('ptr'),geom('start'));sample(c,i);
  c.branch(p('word'),lab('fail'),lab('checkLive'));assert.equal(c.pc,lab('checkLive'));
  code(c,p('tag'),3,lab('readFields'),lab('fail'));assert.equal(c.pc,lab('readFields'));
  for(const f of fields) {
    const dest=parts(i,f);
    if (f.type==='scalar') {
      matchBits(c,i,dest[0],scalarWidths[f.size],lab('fail'));c.word('LT',p('test'),dest[0],sizes[f.size]);
      c.branch(p('test'),c.pc+2,lab('fail'));
    } else if (f.type==='word') matchWord(c,i,dest,lab('fail'));
    else {
      matchBits(c,i,dest[0],3,lab('fail')); c.word('LT',p('test'),dest[0],'compact.literal.six');
      c.branch(p('test'),c.pc+2,lab('fail'));matchWord(c,i,dest.slice(1),lab('fail'));
      const present=lab('present.'+f.id), after=lab('next.'+f.id);
      c.branch(dest[0],present,f.required?lab('fail'):c.pc+2);
      if(!f.required){c.word('OR',p('test'),dest[1],dest[2]);c.branch(p('test'),lab('fail'),after);}
      assert.equal(c.pc,present);
      if(f.name==='outputs') c.word('ADD',bank+'.liveOutputs',bank+'.liveOutputs',one);
      assert.equal(c.pc,after);
    }
  }
  c.set(bank+'.live',1);c.go(end+1);assert.equal(c.pc,lab('fail'));
  for(const k of ['tau','address','cn','leftLane','rightLane']) c.set(bank+'.'+k,0);
  c.closed(end);
}
const c=cursor(labels.serialize);
c.word('COPY',p('ptr'),geom('start'));c.set(p('tag'),3);put(c,p('tag'),zero);
function writeBits(c,reg,n) {
  width(c,n);c.word('COPY',p('word'),reg);const loop=c.pc,end=labels['write-bits@'+
    (loop-(typeof n==='string'?8:6))+'.end'];
  c.branch(p('left'),c.pc+2,end);c.word('AND',p('tag'),p('word'),one);
  c.word('ADD',p('tag'),p('tag'),two);put(c,p('tag'),zero);c.word('SHR',p('word'),p('word'));
  c.sub(p('left'),p('left'),one);c.go(loop);assert.equal(c.pc,end);
}
for(const f of fields) {
  const dest=parts(3,f);
  if(f.type==='scalar') writeBits(c,dest[0],scalarWidths[f.size]);
  else {
    if(f.type==='letter') writeBits(c,dest[0],3);
    dest.slice(-2).forEach((reg,j)=>{c.set(p('tag'),4+j);put(c,p('tag'),reg);});
  }
}
c.seek(0); c.row('SET',{dest:R,immediate:1});c.row('PUBLISH',{a:R,next:0});c.closed(labels.deadStop-1);
const stop=cursor(labels.deadStop);
stop.seek(0);stop.row('SET',{dest:R,immediate:0});stop.row('PUBLISH',{a:R,next:0});stop.closed(rows.length+1);
log('Exact parser and writer schemas:',fields.length,'expanded fields, all 3 input banks, live/dead publication.');


// Recover division operands from the immutable rows, then replay the entire algorithm
// including its two back edges and optional copies. The dividend/denominator cannot
// be scratch registers. Final copies may overwrite a former input.
const divs=[];
for(const [key,[start,end]] of subset('divmod')) {
  const t=cursor(start), lab=s=>labels[key+'.'+s];
  const [mask,half,test,rem,quo]=['mask','half','test','remainder','quotient'].map(k=>'division.'+k);
  const nameAt=pc=>{assert.equal(at(pc).op,'SEEK');return slots[at(pc).immediate];};
  t.set(mask,1);const n=nameAt(t.pc);t.word('SHR',half,n);
  assert.equal(t.pc,lab('lead'));t.word('LT',test,half,mask);t.branch(test,lab('clear'),lab('extend'));
  assert.equal(t.pc,lab('extend'));t.word('SHL',mask,mask);t.go(lab('lead'));
  assert.equal(t.pc,lab('clear'));t.set(rem,0);t.set(quo,0);
  assert.equal(t.pc,lab('digits'));t.branch(mask,t.pc+2,lab('done'));
  t.word('SHL',rem,rem);t.word('SHL',quo,quo);t.word('AND',test,n,mask);t.branch(test,t.pc+2,t.pc+8);
  t.word('ADD',rem,rem,one);
  const den=nameAt(t.pc+2);t.word('LT',test,rem,den);t.branch(test,t.pc+2,t.pc+3);
  const jump=t.pc;t.go(at(jump).next);t.sub(rem,rem,den);t.word('ADD',quo,quo,one);
  assert.equal(t.pc,at(jump).next);t.word('SHR',mask,mask);t.go(lab('digits'));
  assert.equal(t.pc,lab('done'));const outputs={};
  while(t.pc<=end) {
    const src=nameAt(t.pc), dst=nameAt(t.pc+2);assert.ok([quo,rem].includes(src));
    assert.ok(!Object.hasOwn(outputs,src));outputs[src]=dst;t.word('COPY',dst,src);
  }
  for(const field of [n,den,...Object.values(outputs)])
    assert.ok(!field.startsWith('division.') && field!=='subtract.complement' && field!==one);
  t.closed(end);divs.push({start,end,n,den,outputs});
}
assert.equal(divs.length,76);
const counts=new Map();
for(const {n,den} of divs) counts.set(n+' / '+den,1+(counts.get(n+' / '+den)??0));
log('Exact divmod instances (dividend / divisor, count):');
for(const [name,count] of counts) log(count,name);
if(!mutating) {
 const bounds=readFileSync(new URL('./LOOP-BOUNDS.md',import.meta.url),'utf8');
 const printed=new Map([...bounds.matchAll(/^\| `([^`]+)` \| `([^`]+)` \| (\d+) \|/gm)]
   .map(([,a,b,n])=>[a+' / '+b,Number(n)]));
 assert.deepEqual(printed,counts,'division pairs in the proof');
}

// A positional rename checks the entire 4897-row intent graph, including all
// destinations and continuations, independently of the emitter's internal labels.
const intents=subset('old-head-intent');
function normalized(i) {
  const [lo,hi]=intents[i][1];
  return rows.slice(lo-2,hi-1).map(r=>{
    function target(pc) {assert.ok(pc===0 || pc>=lo && pc<=hi+1);return pc===0?'unused':pc-lo;}
    function role(s) {
      return s.replace('compact.tuple.'+i+'.','input.').replace('compact.pose.'+i+'.','pose.')
        .replace('dispatch.'+banks[i]+'.','image.');
    }
    return {...r, next:target(r.next),zero:target(r.zero),
      immediate:r.op==='SEEK'?role(slots[r.immediate]):r.immediate};
  });
}
assert.equal(intents.length,3);const common=normalized(0);
assert.deepEqual(normalized(1),common);assert.deepEqual(normalized(2),common);
log('All 3 represented head intents reduce to one',common.length,'row graph.');

// Check that assembler helpers retained their documented instruction forms at EVERY emission,
// checking each primitive's encoded operands and branch destinations at its call site.
// This is a compilation check. Correctness of the calling program is the composition proof.
if (!pinsOff) {
const {Assembler}=await import(new URL('structural-tape.mjs',root));
const discharged={};
function intercept(name,check) {
  const emit=Assembler.prototype[name];
  Assembler.prototype[name]=function(...args) {
    const start=this.here();const value=emit.apply(this,args);
    const t=cursor(start);check(t,args);assert.equal(t.pc,this.here());
    discharged[name]=(discharged[name]??0)+1;return value;
  };
}
const lower=t=>typeof t==='string'?labels[t]:t;
intercept('set',(t,[dst,v])=>t.set(dst,v));
intercept('copy',(t,[dst,src])=>t.word('COPY',dst,src));
intercept('word',(t,[op,dst,l,r=l])=> {
  t.word(op,dst,l,['ADD','AND','OR','XOR','EQ','LT'].includes(op)?r:undefined);
});
intercept('test',(t,[reg,yes,no])=>t.branch(reg,lower(yes),lower(no)));
intercept('go',(t,[next])=>t.go(lower(next)));
assert.deepEqual(compactProgram(),program);
log('All assembler calls checked against independently decoded ROM',JSON.stringify(discharged));

}
// Count the schedule symbolically as triples of coefficients of (1,P0,E).
const lengths=[0,0,0], routes=(arr)=>{for(const r of arr){
  if(r.k){lengths[0]+=2;lengths[1]+=Math.abs(r.k);}else lengths[0]++;
}};
for(const step of rep.instructions) {
  switch(step.op){
    case 'input_routes': routes(rep.inputRoutes);break;
    case 'output_routes': routes(rep.outputRoutes);break;
    case 'gather_route': routes([step]);break;
    case 'idle_remainder': break;
    default:
      if(step.repeat==='P0')lengths[1]++;
      else if(step.repeat==='w^64')lengths[2]++;
      else lengths[0]+=step.repeat??1;
  }
}
assert.deepEqual(lengths,[37,36,1]);
for(const r of rep.inputRoutes) {
  assert.equal(r.k,r.dest-5*r.supplier-r.source);assert.equal(r.bank,r.source-1);
  assert.equal(r.dest,2+r.supplier);
}
assert.equal(new Set(rep.inputRoutes.map(r=>r.supplier+','+r.source)).size,9);
for(const r of rep.outputRoutes) assert.equal(r.k,r.dest-2);
log('Exact outer plan: 37 + 36 P0 + E.');


// From a stable open RUN segment, check the synchronous three-cell projection
// directly against the following independent single-head transition specification.
if (!mutating) {
const {proposeReceiver}=await import(new URL('receiver-machine.mjs',root));
const probes={wall:Array(13).fill(false),mode:Array(5).fill(false)};
const specs=Object.keys(rec.rows);
const open={wall:false,mode:true,reference:false,work:{...blankCell(),wave:true}};
const wall={wall:true,mode:true,reference:false,work:blankCell()};
function readerSpec(id,r,w,le,re,ref) {
  const out=(st,dx=0,patch={})=>({st,dx,patch});
  switch(r.op) {
    case 'stop':case 'abort':return out(null);
    case 'jump':return out(r.next);
    case 'home':return le?out(r.target):out(id,-1);
    case 'seekRight':return re?out(r.next):out(id,1);
    case 'launch':return re?out(null):out(r.next,1,{literal:r.bit});
    case 'ready':return out(r.next,0,{binReady:true});
    case 'mark':return out(r.next,0,{cursor:true});
    case 'cursor':
      if(!w.cursor)return re?out(null):out(id,1);
      if(r.action==='next')return re?out(r.targets[1],0,{cursor:false}):out(r.targets[2],1,{cursor:false});
      if(r.action==='read_literal')return out(r.targets[w.literal===null?0:1+w.literal],0,w.literal===null?{cursor:false}:{});
      if(r.action==='read_ref')return out(r.targets[+ref]);
      assert.ok(['publish0','publish1'].includes(r.action));return out(r.targets[0],0,{display:+r.action.slice(-1)});
    case 'ifodd':return out(w.digits[r.a]%2?r.yes:r.no);
    case 'compare': {
      const d=w.digits[r.a]-(r.immediate??(r.b?w.digits[r.b]:0));
      const sign=d===0?r.m:Math.sign(d);
      return re?out(r.targets[1+sign]):out(r.ids[1+sign],1);
    }
    case 'sweep': {
      const x=w.digits[r.dest],y=r.src?w.digits[r.src]:0;
      const integers={inc:x+r.m,dec:x-r.m,add:x+y+r.m,shl:x*2+r.m,
        shr:Math.floor((x+16*r.m)/2),copy:y,clear:0};
      const v=integers[r.action]; assert.ok(Number.isInteger(v));
      const patch={digits:{...w.digits,[r.dest]:(v+16)%16}};
      if(r.action==='shr')return le?out(r.next,0,patch):out(r.ids[x%2],-1,patch);
      const carry=+(v<0||v>=16);return re?out(carry?r.abort:r.next,0,patch):out(r.ids[carry],1,patch);
    }
    case 'flip':case 'zeroTail':case 'constant': {
      if(r.op==='constant' && re && !r.last)return out(r.overflow);
      const v=r.op==='flip'?(w.digits[r.a]^1):r.op==='constant'?r.digit:0;
      const patch={digits:{...w.digits,[r.a]:v}};
      if(r.op==='flip'||re)return out(r.next,0,patch);
      return out(r.op==='constant'?r.more:id,1,patch);
    }
    default:assert.fail('unrecognized row '+r.op);
  }
}
let localCases=0;
for(const [id,r] of Object.entries(rec.rows)) {
  const xs=['sweep','compare','flip','ifodd'].includes(r.op)?16:1;
  const ys=r.src||r.b?16:1;
  const src=r.dest??r.a,other=r.src??r.b;
  for(let x=0;x<xs;x++) for(let y=0;y<ys;y++) {
    if(src && src===other && x!==y)continue;
    const digits={...open.work.digits};if(src)digits[src]=x;if(other)digits[other]=y;
    for(const le of [false,true])for(const re of [false,true]) {
      const left=le?wall:open,right=re?wall:open;
      const cases=r.op==='cursor'?[[false,null,false],[true,null,false],[true,0,false],[true,1,true]]:[[false,null,false]];
      for(const [cursor,literal,reference] of cases) {
        const work={...open.work,digits,head:{state:id,slow:false},modeDelay:le,cursor,literal};
        const center={...open,work,reference};
        const {st,dx,patch}=readerSpec(id,r,work,le,re,reference);
        assert.ok(st===null||Object.hasOwn(rec.rows,st));assert.ok(!(dx<0&&le||dx>0&&re));
        const actual=proposeReceiver(rec,[left,center,right],reference,probes).work;
        const expect={...work,...patch,head:st!==null&&dx===0?{state:st,slow:true}:null};
        assert.deepEqual(actual,expect);
        for(const dir of [-1,1]){
          const tri=dir<0?[open,left,center]:[center,right,open];
          const dest=proposeReceiver(rec,tri,false,probes).work;
          assert.deepEqual(dest.head,dx===dir&&st!==null?{state:st,slow:true}:null);
        }
        localCases++;
      }
    }
  }
}
assert.equal(specs.length,573);assert.equal(rec.routineStates,552);assert.equal(rec.launchStates,21);
const enc=makeWorkEncoding(rec),sw=16n**26n*9n*32n*1147n;
assert.equal(enc.cardinality,sw);
const countsFields=fields.reduce((h,f)=>{const k=f.type==='scalar'?f.size:f.required?'required':f.type;
 h[k]=(h[k]??0)+1;return h;},{});
assert.deepEqual(countsFields,{T:1,'16*P0':1,required:1,'2':8,letter:11,Q:1,F:1,word:20,'M+1':2});
const mh=1280137602001n,bh=1000100n,vh=1000100n,sh=4000101n;
const po=physicalOffsets({mh,bh,vh,sh}), ref=bh+2n+2n*vh-1n;
assert.equal(po.D,2n+mh*(ref+195n*sh));assert.equal(po.D,1002373339998272611998n);
assert.equal(po.r,2n*po.D-1n);
for(const i of [0n,mh-1n]) {
 const a=po.referenceBase(i);assert.equal(a,1n+i*(ref+195n*sh));
 for(const j of [0n,sh-1n]){
   const b=po.receiverBase(i,j);assert.equal(b,a+ref+195n*j);
   for(const [o,kind] of [[0,'receiver-probe'],[17,'receiver-probe'],[18,'wall'],[76,'wall'],
                           [77,'mode'],[135,'mode'],[136,'work'],[194,'work']])
     assert.deepEqual(po.assign(b+BigInt(o)),{kind,channel:i,owner:j});
 }
}
log('Receiver local table / three-site delivery cases:',localCases);
log('Receiver rows, work symbols, stride, radius:',specs.length,String(sw),String(po.D),String(po.r));

// Regression for the original loss of an odd integer above 2^53.
// The small allocatable geometry isolates the conversion used for every body.
const wWide=1n<<44n, mWide=128n*(4n*wWide+8n), value=(1n<<53n)+1n;
assert.ok(value<=mWide);
const small=packetCodec({P0:4096n,T:128n,M:mWide,Q:44392,F:10368,K:9,width:8,tapeSlots:8});
const state=small.defaultState();state.fromLeft=value;
const read=small.unpackBody(small.packBody(state));assert.ok(read.ok);
assert.equal(read.value.fromLeft,value);
log('Host codec wide-counter witness:',String(value),'decodes as',String(read.value.fromLeft));

// Record an actual halting transition on a true reachable unary input.
let us=U.initial, head=0, steps=0;const tape=new Map();
while(steps<1000000) {
 const ch=tape.get(head)??U.blank;const [next,write,dx]=U.rows[us][U.symbols.indexOf(ch)];
 steps++;
 if(next===U.halt){log('Reachable halted shortcut on unary zero:',{steps,us,head,ch,next,write,dx});break;}
 tape.set(head,write);head=Math.max(0,head+dx);us=next;
}
assert.ok(steps<1000000);


const {verifierPatch}=await moduleOf('native-machine');
const leftSite={...small.defaultState(),pi:0n,rightLane:1};
const midSite={...small.defaultState(),pi:1n,fromLeft:1n<<53n};
const vp=verifierPatch(leftSite,midSite,null,{verifyOp:'shift'},{P:20480n,M:mWide,d:4n*wWide+8n});
assert.equal(vp.fromLeft,value);
log('Exact increment at 2^53:',String(vp.fromLeft));
}
// Verify all preamble instructions. Structured branches are checked against
// the actual positions reached by consuming their two arms in order.
function conditional(c,reg,yes,no) {
  const start=c.pc,j=at(start+1);
  c.branch(reg,start+2,j.zero);yes();
  if(no){const end=at(c.pc).next;c.go(end);assert.equal(c.pc,j.zero);no();assert.equal(c.pc,end);}
  else assert.equal(c.pc,j.zero);
}
const init=cursor(labels.compactEntry);
for(const [i,name] of isa.geometryNames.entries()){init.seek(geom(name));init.row('GEOMETRY',{dest:D,immediate:i});}
for(const [s,v] of [[zero,0],[one,1],[two,2],['compact.literal.three',3],['compact.literal.six',6],['compact.literal.four',4]]) init.set(s,v);
init.word('ADD','literal.epoch',geom('M'),one);
const hregs=U.wordLatches.map(n=>'compact.lambda.'+n);
const pr=k=>'compact.promotion.'+k, low=hregs.map(x=>x+'.lo'),high=hregs.map(x=>x+'.hi');
const [mode,mask,thr,headReg,stateReg,...planes]=low;
assert.deepEqual(U.wordLatches,['mode','mask','threshold','head','state','plane.1','plane.|','plane.$','plane.@']);
assert.deepEqual(U.symbols,['_','1','|','$','@']);
for(const [i,dst] of [pr('z0'),pr('z1'),pr('z2'),...low].entries()){
  init.seek(0);init.row('LATCH',{dest:R,immediate:i});init.capture(dst,R);
}
for(const dst of [...high,pr('zLo'),pr('zHi')])init.set(dst,0);
const plab=s=>labels['promotion@3503.'+s],T=pr('test'),tmp=pr('temporary');
assert.equal(init.pc,3503);
init.word('EQ',T,mode,two);init.branch(T,labels.deadStop,init.pc+2);
init.word('ZERO',T,mode);init.branch(T,init.pc+2,plab('locked'));
init.word('XOR',pr('flips'),pr('z0'),pr('z1'));init.word('XOR',tmp,pr('z1'),pr('z2'));
init.word('AND',pr('flips'),pr('flips'),tmp);init.word('POPCOUNT',pr('flips'),pr('flips'));
init.word('LT',T,thr,pr('flips'));init.branch(T,plab('lock'),init.pc+2);
init.word('ADD',tmp,mask,one);init.word('ZERO',high[1],tmp);
init.word('OR',mask,mask,tmp);init.word('COPY',pr('zLo'),pr('z0'));init.go(plab('end'));
assert.equal(init.pc,plab('lock'));
for(const r of planes)init.set(r,0);
init.word('COPY',planes[0],mask);init.word('COPY',stateReg,geom('U_initial'));
init.set(headReg,1);init.set(mode,1);init.set(mask,0);init.set(thr,0);init.go(plab('end'));
assert.equal(init.pc,plab('locked'));init.set(pr('seen'),0);
for(const [i,reg] of planes.entries()){
  init.word('AND',T,reg,headReg);conditional(init,T,()=>init.set(pr('seen'),i+1));
}
const idx=pr('index');
init.word('SHL',idx,stateReg);init.word('SHL',idx,idx);init.word('ADD',idx,idx,stateReg);init.word('ADD',idx,idx,pr('seen'));
for(const [i,to] of ['next','write','direction'].entries()){
  init.seek(idx);init.row('U_TABLE',{dest:R,a:D,immediate:i});init.capture(pr(to),R);
}
init.word('EQ',T,pr('next'),geom('U_halt'));init.branch(T,labels.deadStop,init.pc+2);
init.word('COPY',stateReg,pr('next'));
for(const [i,reg] of planes.entries()){
  init.word('NOT',tmp,headReg);init.word('AND',reg,reg,tmp);
  init.set(p('value'),i+1);init.word('EQ',T,pr('write'),p('value'));
  conditional(init,T,()=>init.word('OR',reg,reg,headReg));
}
init.word('EQ',T,pr('direction'),one);
conditional(init,T,()=>{init.word('EQ',T,headReg,one);conditional(init,T,()=>{},()=>init.word('SHR',headReg,headReg));});
init.word('EQ',T,pr('direction'),two);
conditional(init,T,()=>{init.word('SHL',headReg,headReg);init.word('ZERO',high[3],headReg);});
assert.equal(init.pc,plab('end'));
init.seek(geom('quoteBlocks'));init.row('WORD',{dest:B,a:D});
init.dynamic(geom('quoteBase'));init.row('SET',{dest:A,immediate:0});
const check=init.pc;
init.row('WORD',{alu:'LT',dest:R,a:A,b:B});init.row('TEST',{a:R,next:init.pc+1,zero:3832});
init.row('FLAGS');init.row('QUOTE',{dest:D,a:A});init.row('SET',{dest:R,immediate:1});
init.row('WORD',{alu:'ADD',dest:A,a:A,b:R,move:2,next:check});init.closed(3831);
assert.deepEqual(at(2),{op:'PASS',move:0,dest:0,a:0,b:0,alu:'COPY',immediate:0,next:labels.compactEntry,zero:0});
log('Exact preamble: every literal, latch, SEARCH/LOCKED/halt branch and quotation-copy row.');

// Verify that all used row fetch coordinates and field masks recover the canonical bytes.
if(!mutating) {
const blocks=[];
for(let i=0;i<rom.length;i+=1024) {
 const chunk=Buffer.from(rom.subarray(i,i+1024)).reverse();blocks.push(BigInt('0x'+chunk.toString('hex')));
}
for(const [i,row] of rows.entries()){
  let z=blocks[Math.floor(i/64)] >> BigInt(128*(i%64));
  for(const [key,w] of [['op',8],['move',8],['dest',8],['a',8],['b',8],['alu',8],['immediate',16],['next',32],['zero',32]]){
    const v=Number(z% (1n<<BigInt(w)));z>>=BigInt(w);
    assert.equal(key==='op'?isa.opcodes[v]:key==='alu'?isa.alu[v]:v,row[key]);
  }
}
log('All 44390 fetches agree, 694 padded quote blocks.');

}
// Match the scalar and paired-word implementation of a represented intent.
// All selectors are checked, including selector cases absent in the finite ROM.
function div(c,n,den,q,r){
  const d=divs.find(d=>d.start===c.pc);
  assert.ok(d,'missing division at '+c.pc);assert.equal(d.n,n);assert.equal(d.den,den);
  const want={};if(q)want['division.quotient']=q;if(r)want['division.remainder']=r;
  assert.deepEqual(d.outputs,want);
  while(c.pc<=d.end){const {op,...args}=at(c.pc);c.row(op,args);}
}
const F=k=>'dispatch.decode.'+k, test=F('test'), temp=F('temp'), co=F('constant');
function literalTest(c,src,v){c.set(co,v);c.word('EQ',test,src,co);}
function select(c,reg,actions,reject) {
  const exit=[];
  for(const [i,action] of actions.entries()) {
    literalTest(c,reg,i);const no=at(c.pc+1).zero;c.branch(test,c.pc+2,no);
    action(i);exit.push(at(c.pc).next);c.go(at(c.pc).next);assert.equal(c.pc,no);
  }
  if(reject)c.go(reject);assert.ok(exit.every(pc=>pc===c.pc));
}
const ir=cursor(22553),I=ir,il=s=>labels['old-head-intent@22553.'+s];
const bad=il('reject'),store=il('store');
const pair=n=>[F(n+'Lo'),F(n+'Hi')],x=pair('a'),y=pair('b'),v=pair('v');
const tr=(f,i=0)=>parts(i,fields.find(a=>a.id===f)), field=f=>tr(f)[0];
const image=k=>'dispatch.left.'+k;
const loc='compact.pose.0.address', fifth='compact.pose.0.fifth';
const wordBank=Array.from({length:8},(_,j)=>tr('tape.words.'+j));
const outBank=Array.from({length:8},(_,j)=>['lo','hi'].map(s=>image('word.'+j+'.'+s)));
const latchBank=[...Array.from({length:3},(_,j)=>tr('external.'+j)),...Array.from({length:9},(_,j)=>tr('parameter.'+j))];
const cp=(a,b)=>a.forEach((k,i)=>I.word('COPY',k,b[i]));
I.set(image('head'),0);I.set(image('move'),0);I.word('COPY',image('flags'),field('tape.flags'));
I.word('COPY',image('invalid'),field('invalid'));wordBank.forEach((w,j)=>cp(outBank[j],w));
I.word('EQ',test,fifth,two);I.branch(test,I.pc+2,il('end'));
const oldPC=field('tape.head');
I.branch(oldPC,I.pc+2,il('end'));I.word('EQ',test,oldPC,one);I.branch(test,bad,I.pc+2);
I.word('COPY',F('ready'),oldPC);
I.sub(F('pc'),oldPC,two);div(I,F('pc'),F('blockRows'),F('block'),F('offset'));
I.word('ADD',F('block'),F('block'),geom('quoteBase'));I.dynamic(F('block'));
I.row('WORD',{dest:R,a:D});I.capture(F('word'),R);I.word('COPY',F('shift'),F('offset'));
for(let i=0;i<7;i++)I.word('SHL',F('shift'),F('shift'));
I.seek(F('word'));I.row('WORD',{dest:A,a:D});I.seek(F('shift'));I.row('WORD',{dest:B,a:D});
I.row('SET',{dest:R});I.row('WORD',{alu:'NOT',dest:R,a:R});const top=I.pc;
I.row('TEST',{a:B,next:top+1,zero:top+3});I.row('WORD',{alu:'SHR',dest:A,a:A});
I.row('WORD',{alu:'ADD',dest:B,a:B,b:R,next:top});
const columns=[['op',8],['move',8],['dest',8],['sourceA',8],['sourceB',8],['alu',8],['immediate',16],['next',32],['zero',32]];
for(const [col,n] of columns){
  I.seek(F('mask'+n));I.row('WORD',{dest:B,a:D});I.row('WORD',{alu:'AND',dest:R,a:A,b:B});I.capture(F(col),R);
  if(col!=='zero')for(let j=0;j<n;j++)I.row('WORD',{alu:'SHR',dest:A,a:A});
}
I.word('COPY',image('head'),F('next'));I.word('COPY',image('move'),F('move'));
const load=(sel,bank,a)=>select(I,sel,bank.map(src=>()=>cp(a,src)),bad);
const leftarg=()=>load(F('sourceA'),wordBank,x), rightarg=()=>load(F('sourceB'),wordBank,y);
const zeroPair=()=>v.forEach(k=>I.set(k,0));
const readROM=(op,imm=0)=>{I.seek(x[0]);I.row(op,{dest:R,a:D,immediate:imm});I.capture(v[0],R);};
function movement(lo,hi) {
 const mkey='tape-seek@'+I.pc, m=k=>labels[mkey+'.'+k];
 I.branch(hi,m('right'),I.pc+2);I.word('EQ',test,loc,lo);I.branch(test,m('end'),I.pc+2);
 I.word('LT',test,loc,lo);I.branch(test,m('right'),m('left'));
 assert.equal(I.pc,m('right'));I.set(image('move'),2);I.go(m('again'));
 assert.equal(I.pc,m('left'));I.set(image('move'),1);
 assert.equal(I.pc,m('again'));I.word('COPY',image('head'),F('ready'));assert.equal(I.pc,m('end'));
}
function alu(op){
 const carry=F('carry');
 if(['AND','OR','XOR','NOT','COPY'].includes(op)) {
   for(const j of [0,1])I.word(op,v[j],x[j],['NOT','COPY'].includes(op)?undefined:y[j]);
 }else switch(op){
   case 'ADD':I.word('ADD',v[0],x[0],y[0]);I.word('LT',carry,v[0],x[0]);I.word('ADD',v[1],x[1],y[1]);I.word('ADD',v[1],v[1],carry);break;
   case 'SHL':I.word('SHL',v[0],x[0]);I.word('SHR',temp,v[0]);I.word('LT',carry,temp,x[0]);
     I.word('SHL',v[1],x[1]);I.word('OR',v[1],v[1],carry);break;
   case 'SHR':I.word('SHR',v[0],x[0]);I.word('SHR',v[1],x[1]);I.word('AND',carry,x[1],one);
     conditional(I,carry,()=>I.word('OR',v[0],v[0],F('seam')));break;
   case 'EQ':I.word('EQ',v[0],x[0],y[0]);I.word('EQ',carry,x[1],y[1]);I.word('AND',v[0],v[0],carry);I.set(v[1],0);break;
   case 'LT':I.word('EQ',carry,x[1],y[1]);conditional(I,carry,()=>I.word('LT',v[0],x[0],y[0]),()=>I.word('LT',v[0],x[1],y[1]));I.set(v[1],0);break;
   case 'ZERO':I.word('OR',temp,...x);I.word('ZERO',v[0],temp);I.set(v[1],0);break;
   case 'POPCOUNT':I.word('POPCOUNT',v[0],x[0]);I.word('POPCOUNT',carry,x[1]);I.word('ADD',v[0],v[0],carry);I.set(v[1],0);break;
   default:assert.fail(op);
 }
}
function action(op){
 const imm=F('immediate'), pieces=F('pieces'),tiny=F('tiny'),flags=field('tape.flags');
 switch(op){
  case 'PASS':break;
  case 'SET':I.word('COPY',v[0],imm);I.set(v[1],0);I.go(store);break;
  case 'WORD':leftarg();rightarg();select(I,F('alu'),isa.alu.map(a=>()=>alu(a)),bad);I.go(store);break;
  case 'TEST':leftarg();I.word('OR',temp,...x);conditional(I,temp,()=>{},()=>I.word('COPY',image('head'),F('zero')));break;
  case 'FLAGS':I.word('COPY',image('flags'),imm);break;
  case 'SEEK':I.word('ADD',F('pos'),geom('u'),imm);movement(F('pos'),zero);break;
  case 'SEEK_WORD':leftarg();movement(...x);break;
  case 'PUBLISH':leftarg();I.word('OR',temp,...x);I.word('ZERO',temp,temp);I.word('ZERO',image('invalid'),temp);break;
  case 'LATCH':load(imm,latchBank,v);I.go(store);break;
  case 'GEOMETRY':select(I,imm,isa.geometryNames.map(name=>()=>I.word('COPY',v[0],geom(name))),bad);
    I.set(v[1],0);I.go(store);break;
  case 'QUOTE':leftarg();zeroPair();conditional(I,x[1],()=>{},()=>readROM('QUOTE'));I.go(store);break;
  case 'TAG': select(I,imm,Array.from({length:7},(_,j)=>()=>{
    I.set(pieces,j<4?6**j:1296*2**(j-4));div(I,flags,pieces,tiny,null);
    I.set(pieces,j<4?6:2);div(I,tiny,pieces,null,v[0]);
  }),bad);I.set(v[1],0);I.go(store);break;
  case 'TAG_OUT':
    leftarg();I.set(pieces,6);I.word('LT',test,x[0],pieces);I.word('ZERO',temp,x[1]);
    I.word('AND',test,test,temp);I.branch(test,I.pc+2,bad);
    I.set(pieces,216);div(I,flags,pieces,tiny,null);I.set(pieces,6);div(I,tiny,pieces,null,pieces);
    I.sub(pieces,x[0],pieces);I.word('COPY',tiny,pieces);
    for(let n=1;n<=7;n++){I.word('SHL',tiny,tiny);if(216 & 2**n)I.word('ADD',image('flags'),image('flags'),tiny);}
    break;
  case 'U_TABLE':leftarg();zeroPair();conditional(I,x[1],()=>{},()=>select(I,imm,[0,1,2].map(j=>()=>readROM('U_TABLE',j)),bad));
    I.go(store);break;
  default:assert.fail(op);
 }
}
select(I,F('op'),isa.opcodes.map(op=>()=>action(op)),bad);
I.go(il('end'));assert.equal(I.pc,store);select(I,F('dest'),outBank.map(dst=>()=>cp(dst,v)),bad);
I.go(il('end'));assert.equal(I.pc,bad);I.set(image('head'),1);I.set(image('move'),0);
I.closed(intents[0][1][1]);
log('Complete 4897-row represented intent matched: fetch, 14 opcodes, 12 ALUs, operands, effects, reject.');


// Check the complete transaction dispatch, including every routed assignment.
const res=(name)=>tr(name,3);
const pos=(i,k)=>'compact.pose.'+i+'.'+k, st=k=>'compact.repetition.'+k;
const strictL='bond.strictLeft',strictR='bond.strictRight';
const scalar=(name,i=1)=>tr(name,i)[0];
function copyParts(c,dst,src){assert.equal(dst.length,src.length);dst.forEach((a,i)=>c.word('COPY',a,src[i]));}
function erase(c,id){res(id).forEach(a=>c.set(a,0));}
function immEq(c,dest,src,i){c.set(p('value'),i);c.word('EQ',dest,src,p('value'));}
function addressed(c,i,yes,no){
  immEq(c,p('test'),pos(1,'fifth'),i);conditional(c,p('test'),yes,no);
}
function chooseBank(c,op){
  for(let i=0;i<3;i++){immEq(c,p('test'),'out.repeat',i);conditional(c,p('test'),()=>op('outputs.'+i));}
}
function neutral(c,position,dest) {
  const end=regions['neutral-letter@'+c.pc][1]+1;
  c.set(dest,1);c.word('LT',p('test'),position,geom('start'));c.branch(p('test'),end,c.pc+2);
  c.sub(p('abs'),position,geom('start'));c.word('LT',p('test'),p('abs'),geom('bodyLength'));
  c.branch(p('test'),c.pc+2,end);
  const runs=[];
  function add(n,tag){const a=runs.at(-1);if(a && a[1]===tag&&typeof n==='number'&&typeof a[0]==='number')a[0]+=n;
    else runs.push([n,tag]);}
  add(1,2);
  for(const f of fields) {
    if(f.type==='scalar')add(scalarWidths[f.size],2);
    else{if(f.type==='letter')add(3,2);add(1,4);add(1,5);}
  }
  for(const [n,tag] of runs){
    if(typeof n==='string')c.word('COPY',p('width'),geom(n));else c.set(p('width'),n);
    c.word('LT',p('test'),p('abs'),p('width'));c.branch(p('test'),c.pc+2,c.pc+5);
    c.set(dest,tag);c.go(end);c.sub(p('abs'),p('abs'),p('width'));
  }
  assert.equal(c.pc,end);
}
function voteRows(c,letters,out,filler) {
 const base='letter-vote@'+c.pc, lab=s=>labels[base+'.'+s];
 function equal(a,b){c.word('EQ',p('test'),a[0],b[0]);for(const i of [1,2]){
  c.word('EQ',p('sum'),a[i],b[i]);c.word('AND',p('test'),p('test'),p('sum'));}}
 for(const [i,j,winner] of [[0,1,'a'],[0,2,'a'],[1,2,'b']]){
   equal(letters[i],letters[j]);c.branch(p('test'),lab(winner),c.pc+2);
 }
 c.branch(letters[0][0],lab('a'),lab('b'));assert.equal(c.pc,lab('a'));
 copyParts(c,out,letters[0]);c.go(lab('fallback'));assert.equal(c.pc,lab('b'));
 copyParts(c,out,letters[1]);assert.equal(c.pc,lab('fallback'));
 if(filler)conditional(c,out[0],()=>{},()=>{c.set(out[0],1);c.set(out[1],0);c.set(out[2],0);});
}
function arbitration(c) {
  const key='move-conflict@'+c.pc,lab=s=>labels[key+'.'+s],head=res('tape.head')[0];
  c.set(head,0);c.word('EQ',test,pos(1,'fifth'),two);c.branch(test,c.pc+2,labels.serialize);
  const names=(i,k)=>'dispatch.'+banks[i]+'.'+k;
  const cword=(i,j)=>['lo','hi'].map(h=>names(i,'word.'+j+'.'+h));
  for(let j=0;j<8;j++)copyParts(c,res('tape.words.'+j),cword(1,j));
  for(const [dst,src] of [['tape.flags','flags'],['invalid','invalid']])c.word('COPY',res(dst)[0],names(1,src));
  c.word('ZERO',test,names(1,'move'));c.branch(test,c.pc+2,lab('checkLeft'));
  c.branch(names(1,'head'),c.pc+2,lab('checkLeft'));c.word('COPY',head,names(1,'head'));c.go(lab('end'));
  for(const [side,j,dir,strict,fail] of [['checkLeft',0,two,strictL,'checkRight'],['checkRight',2,one,strictR,'end']]){
    assert.equal(c.pc,lab(side));c.word('EQ',test,names(j,'move'),dir);c.word('AND',test,test,strict);
    c.branch(test,c.pc+2,lab(fail));c.branch(names(j,'head'),c.pc+2,lab(fail));c.word('COPY',head,names(j,'head'));
    for(const k of [4,5,6])copyParts(c,res('tape.words.'+k),cword(j,k));
    if(j===0)c.go(lab('end'));
  }
  assert.equal(c.pc,lab('end'));
}
function matchEval(c){
  for(const bits of [8,16,32]){
    c.set(F('mask'+bits),bits===8?255:65535);
    if(bits===32){c.word('COPY',F('tiny'),F('mask32'));
      for(let i=0;i<16;i++)c.word('SHL',F('mask32'),F('mask32'));
      c.word('OR',F('mask32'),F('mask32'),F('tiny'));}
  }
  c.set(F('blockRows'),64);c.word('NOT',temp,zero);c.word('SHR',F('seam'),temp);c.word('XOR',F('seam'),temp,F('seam'));
  for(const [, [start,end]] of intents) {
    assert.equal(c.pc,start);while(c.pc<=end){const {op,...args}=at(c.pc);c.row(op,args);}
  }
  arbitration(c);
}
const plan=[];
function insertRoutes(rs,dir){
  for(const r of rs) for(const op of r.k?['inject','shift','overwrite']:['route_local'])
    plan.push({op,dir,r,count:op==='shift'?'P':'1',mult:Math.abs(r.k)});
}
for(const a of rep.instructions) {
 if(a.op==='input_routes')insertRoutes(rep.inputRoutes,'input');
 else if(a.op==='output_routes')insertRoutes(rep.outputRoutes,'output');
 else if(a.op==='gather_route')insertRoutes([a],'gather');
 else if(a.op!=='idle_remainder')plan.push({op:a.op,count:a.repeat==='w^64'?'E':a.repeat==='P0'?'P':String(a.repeat??1),mult:1});
}
const tx=cursor(labels.repetitionDispatch);
for(let j=0;j<3;j++) {
 tx.set(pos(j,'fifth'),6);tx.word('LT',p('test'),banks[j]+'.address',geom('addrEnd'));
 tx.word('AND',p('test'),p('test'),banks[j]+'.live');
 conditional(tx,p('test'),()=>{
  tx.word('LT',p('test'),banks[j]+'.address',geom('bias'));tx.word('ZERO',p('test'),p('test'));
  tx.word('LT',st('test'),banks[j]+'.address',geom('ordinaryEnd'));tx.word('AND',p('test'),p('test'),st('test'));
  conditional(tx,p('test'),()=>{
    tx.sub(pos(j,'address'),banks[j]+'.address',geom('bias'));
    div(tx,pos(j,'address'),geom('P0'),pos(j,'fifth'),pos(j,'offset'));
  });
 });
}
for(const [j,s,link] of [[0,'leftIn',strictL],[2,'rightIn',strictR]]){
 tx.word('EQ',st(s),pos(j,'fifth'),pos(1,'fifth'));tx.word('AND',st(s),st(s),link);
}
tx.word('COPY',st('step'),'out.repeatOffset');
function transaction(c,{op,r,dir}) {
 const assign=(dst,j,src=dst)=>copyParts(c,res(dst),tr(src,j)), value=(id,n)=>c.set(res(id)[0],n);
 const flag=p('test'), id0='validationBit.0',id1='validationBit.1',vl0='validationLetter.0',vl1='validationLetter.1';
 if(r) {
   const channel='mail.'+(r.k<0?0:1),pay=dir==='output'?'Y':'X';
   const store=src=>dir==='output'?chooseBank(c,id=>assign(id,1,src)):assign('inputs.'+r.bank,1,src);
   if(op==='route_local')addressed(c,r.dest,()=>store(pay));
   if(op==='inject') {
     if(dir==='gather')addressed(c,r.source,()=>{assign(vl1,1,vl0);assign(id1,1,id0);},()=>{erase(c,vl1);value(id1,1);});
     else addressed(c,r.source,()=>assign(channel,1,pay),()=>erase(c,channel));
   }
   if(op==='shift'){
     const j=r.k<0?2:0;
     conditional(c,r.k<0?'out.gradeRight':'out.gradeLeft',()=>{
       if(dir==='gather'){assign(vl1,j);assign(id1,j);}else assign(channel,j);
     },()=>{if(dir==='gather'){erase(c,vl1);value(id1,1);}else erase(c,channel);});
   }
   if(op==='overwrite')addressed(c,r.dest,()=>{
     if(dir==='gather'){assign('inputs.'+(r.source===1?0:2),1,vl1);if(r.source===1)assign('invalid',1,id1);}
     else store(channel);
   });
   return;
 }
 function within(act) {
   c.word('ZERO',flag,pos(1,'fifth'));c.word('ZERO',flag,flag);
   c.word('LT',st('test'),pos(1,'fifth'),'compact.literal.four');c.word('AND',flag,flag,st('test'));
   conditional(c,flag,act);
 }
 function spread(id) {
   c.word('AND',flag,scalar(id,0),st('leftIn'));c.word('AND',st('test'),scalar(id,2),st('rightIn'));
   c.word('OR',flag,flag,st('test'));c.word('OR',res(id)[0],flag,scalar(id));
 }
 switch(op){
   case 'empty_output':chooseBank(c,id=>erase(c,id));break;
   case 'vote_validate':within(()=>{
     const letter=res(vl0);
     voteRows(c,[0,1,2].map(i=>tr('inputs.'+i,1)),letter,false);
     c.word('ADD',st('position'),geom('P0'),geom('P0'));c.word('ADD',st('position'),st('position'),pos(1,'offset'));
     neutral(c,st('position'),st('type'));c.word('EQ',st('test'),st('type'),two);
     conditional(c,st('test'),()=>{immEq(c,flag,letter[0],2);immEq(c,st('test'),letter[0],3);c.word('OR',flag,flag,st('test'));},
       ()=>c.word('EQ',flag,letter[0],st('type')));
     c.word('ZERO',res(id0)[0],flag);c.word('LT',flag,st('type'),'compact.literal.four');
     conditional(c,flag,()=>{c.word('OR',flag,letter[1],letter[2]);conditional(c,flag,()=>value(id0,1));});
   });break;
   case 'validate_or':within(()=>spread(id0));break;
   case 'init_tape':
     value('tape.head',0);addressed(c,2,()=>{c.word('EQ',flag,pos(1,'address'),geom('u'));conditional(c,flag,()=>value('tape.head',2));});
     value('tape.flags',0);for(let i=0;i<8;i++)erase(c,'tape.words.'+i);erase(c,'Y');erase(c,'invalid');
     addressed(c,2,()=>{const inputs=['inputs.0',vl0,'inputs.2'].map(s=>tr(s,1));
       inputs.forEach((x,i)=>copyParts(c,res('tape.words.'+i),x.slice(1)));
       const f=res('tape.flags')[0];const a=[...inputs.map(x=>x[0]),scalar('invalid'),scalar(id0),scalar(id1)];
       [1,6,36,1296,2592,5184].forEach((v,i)=>{
         c.word('COPY',st('temporary'),a[i]);while(v){if(v&1)c.word('ADD',f,f,st('temporary'));
           v>>=1;if(v)c.word('SHL',st('temporary'),st('temporary'));}
       });
     });break;
   case 'load': addressed(c,2,()=>{
     c.word('LT',flag,pos(1,'address'),geom('u'));conditional(c,flag,()=>{},()=>{
       c.word('ADD',st('cap'),geom('u'),'compact.literal.three');c.word('LT',flag,pos(1,'address'),st('cap'));
       conditional(c,flag,()=>{copyParts(c,res('external.0'),[pr('zLo'),pr('zHi')]);erase(c,'external.1');erase(c,'external.2');
         c.word('EQ',flag,pos(1,'address'),geom('u'));conditional(c,flag,()=>hregs.forEach((_,i)=>copyParts(c,res('parameter.'+i),[low[i],high[i]])));});
     });
   });break;
   case 'load_shift':addressed(c,2,()=>{
     c.word('EQ',st('flag'),pos(1,'address'),geom('u'));
     conditional(c,st('step'),()=>conditional(c,st('flag'),()=>conditional(c,strictR,()=>assign('external.2',2,'external.1'),()=>erase(c,'external.2'))),
     ()=>{c.word('ADD',st('cap'),geom('u'),one);c.word('EQ',flag,pos(1,'address'),st('cap'));c.word('OR',flag,flag,st('flag'));
       conditional(c,flag,()=>conditional(c,strictR,()=>assign('external.1',2,'external.0'),()=>erase(c,'external.1')));});
   });break;
   case 'eval':matchEval(c);break;
   case 'result_flag':addressed(c,2,()=>spread('invalid'));break;
   case 'form_result':erase(c,'Y');addressed(c,2,()=>conditional(c,scalar('invalid'),()=>{
     const dest=res('Y');c.set(dest[0],1);c.word('LT',flag,pos(1,'address'),geom('start'));
     conditional(c,flag,()=>{},()=>{c.sub(p('abs'),pos(1,'address'),geom('start'));
       c.word('LT',flag,p('abs'),geom('bodyLength'));conditional(c,flag,()=>{
         c.set(st('cap'),216);div(c,scalar('tape.flags'),st('cap'),st('temporary'),null);
         div(c,st('temporary'),'compact.literal.six',null,dest[0]);
         conditional(c,dest[0],()=>copyParts(c,dest.slice(1),tr('tape.words.3',1)));
       });
     });
   }));break;
   default: assert.fail(op);
 }
}
for(const step of plan){
 const start=tx.pc,key='transaction-'+step.op+'@'+start;
 if(step.count==='E')tx.word('COPY',st('size'),geom('evaluatorSteps'));
 else if(step.count==='P'){tx.set(st('size'),0);for(let j=0;j<step.mult;j++)tx.word('ADD',st('size'),st('size'),geom('P0'));}
 else tx.set(st('size'),Number(step.count));
 tx.word('LT',p('test'),st('step'),st('size'));tx.branch(p('test'),tx.pc+2,labels[key+'.skip']);
 transaction(tx,step);tx.go(labels.serialize);assert.equal(tx.pc,labels[key+'.skip']);
 tx.sub(st('step'),st('step'),st('size'));assert.equal(tx.pc,regions[key][1]+1);
}
tx.go(labels.serialize);assert.equal(tx.pc,labels.specialResult);
log('Exact ordinary-position projections and all',plan.length,'transaction cases through the final dispatch.');


function copyStructuralScalars(c) {
 for(const key of ['tau','pi','cn','temp','active','leftLane','rightLane','fromLeft','fromRight'])
   c.word('COPY',res(key)[0],'out.'+(key==='pi'?'address':key));
}
const ret=cursor(labels.compactResult);
ret.branch('out.kind',ret.pc+2,labels.deadStop);code(ret,'out.kind',1,ret.pc+10,labels.specialResult);
for(const f of fields)copyParts(ret,parts(3,f),parts(1,f));
copyStructuralScalars(ret);
code(ret,'out.op',11,ret.pc+10,labels.serialize);
ret.word('LT',p('test'),'out.repeatOffset',geom('total'));
ret.branch(p('test'),labels.repetitionDispatch,labels.serialize);assert.equal(ret.pc,labels.repetitionDispatch);
const special=cursor(labels.specialResult);
for(const f of fields)for(const member of parts(3,f))special.set(member,0);
copyStructuralScalars(special);code(special,'out.kind',4,special.pc+10,labels.birthResult);
voteRows(special,[0,1,2].map(i=>tr('outputs.'+i,1)),res('X'),true);special.go(labels.serialize);
assert.equal(special.pc,labels.birthResult);special.word('ADD','residues.number','out.address',geom('residueShift'));
div(special,'residues.number',geom('P'),null,p('abs'));div(special,p('abs'),geom('P0'),null,p('end'));
special.word('ADD',p('selected'),geom('P0'),geom('P0'));special.word('ADD',p('selected'),p('selected'),p('end'));
neutral(special,p('selected'),res('X')[0]);special.go(labels.serialize);assert.equal(special.pc,labels.serialize);
const parseExit=cursor(16219);parseExit.go(labels.structuralEntry);assert.equal(parseExit.pc,labels.compactResult);

// Decompile the entire structural region into address-independent word operations.
// No instruction may enter the interior of a matched multirow operation. Core code
// may not use a moving temporary saved by a preceding operation. The decoder
// fails if it cannot justify an operation using an exact ROM schema.
const instructions=[];
for(let pc=3;pc<labels.compactEntry;) {
 const start=pc,t=cursor(pc),r=at(pc);
 const slotAt=q=>{assert.equal(at(q).op,'SEEK');return slots[at(q).immediate];};
 let out,op,inputs=[];
 const d=divs.find(d=>d.start===pc);
 if(d) {
   op='DIVMOD';out=[d.outputs['division.quotient']??'-',d.outputs['division.remainder']??'-'].join(',');
   inputs=[d.n,d.den];div(t,...inputs,d.outputs['division.quotient'],d.outputs['division.remainder']);
 } else if(r.op==='PASS'){op='GO';inputs=[r.next];t.go(r.next);}
 else {
   const a=slotAt(pc),r1=at(pc+1);
   if(r1.op==='SET'){op='SET';out=a;inputs=[r1.immediate];t.set(a,r1.immediate);}
   else if(r1.op==='TEST'){op='BR';inputs=[a,r1.next,r1.zero];t.branch(...inputs);}
   else {
    const b=slotAt(pc+2),binary=at(pc+3).dest===B;
    op=at(pc+(binary?5:3)).alu;out=binary?slotAt(pc+4):b;
    if(op==='NOT'&&out==='subtract.complement'){
      const sum=slotAt(pc+10);out=slotAt(pc+14);inputs=[sum,a];op='SUB';t.sub(out,...inputs);
    }else{
      inputs=binary?[a,b]:[a];t.word(op,out,...inputs);
    }
   }
 }
 t.closed(t.pc-1);pc=t.pc;
 instructions.push({pc:start,end:pc-1,op,out,inputs});
}
const startSet=new Set(instructions.map(i=>i.pc));
for(const i of instructions){
 if(i.op==='BR'||i.op==='GO'){
  for(const dst of i.inputs.slice(i.op==='BR'?1:0))assert.ok(startSet.has(dst)||dst===labels.compactResult);
 }
 for(const s of i.inputs) if(typeof s==='string')assert.ok(!s.startsWith('division.')&&s!=='subtract.complement');
}
assert.equal(instructions.at(-1).end,3330);
const coreListing=instructions.map(({pc,end,op,out,inputs})=>
  String(pc).padStart(4)+'..'+String(end).padEnd(4)+'  '+(out?out+' = ':'')+op+' '+inputs.join(' ')).join('\n')+'\n';
if(!mutating && process.argv.includes('--core'))process.stdout.write(coreListing);
log('Structural ROM reduced to',instructions.length,'word/control operations; IR SHA256',hash(coreListing));
if (!pinsOff) assert.deepEqual(Object.keys(rec.rows),Object.keys(compileReader(10_000_000_000n,1_000_000n).rows));


const {ISA}=await import(new URL('typed-tape.mjs',root));if(!unpinned)assert.deepEqual(ISA,isa);
// Report the byte-identity pins only for the archival run.
const fingerprint='920e41c1f1787d29be1c514930966c63e8ce58e781880bede10ab3b7275f07bf';
if(!pinsOff) assert.equal(hash(rom),fingerprint);
if(!pinsOff) assert.equal(hash(coreListing),'9cedd4a842d9b52bd61e0e7fe19b81d171172ba9195f11bf1f7b869b3739a552');
const spans=[[2,2],[3,3330],[labels.compactEntry,init.pc-1],...subset('parse-packet').map(k=>k[1]),
 [16219,parseExit.pc-1],[labels.compactResult,ret.pc-1],[labels.repetitionDispatch,tx.pc-1],
 [labels.specialResult,special.pc-1],[labels.serialize,c.pc-1],[labels.deadStop,stop.pc-1]];
let next=2;
for(const [a,b] of spans){assert.equal(a,next);assert.ok(b>=a);next=b+1;}
assert.equal(next,rows.length+2);
log('Exhaustive program partition ['+spans.map(([x,y])=>x+'..'+y).join(', ')+']');
const recvSrc=listing('receiver');
const allowedPrimitive=new Set(['jump','clear','copy','ifzero','ifodd','add','shr','shl','inc','dec','ifgt','ifle',
 'ifne','ifltimm','mark','next','read_literal','read_ref','publish','flip','ready','stop','abort','imm']);
let countExpanded=0,muls=0,lens=0;
for(const line of recvSrc.program){
 const named=line[0].endsWith(':'),op=line[named?1:0];countExpanded+=Number(named);
 if(op==='multiply'){countExpanded+=12+4;muls++;}
 else if(op==='bitlen'){countExpanded+=7+2;lens++;}
 else{assert.ok(allowedPrimitive.has(op));countExpanded++;}
}
// Independent upper count of primitive source-state entries including labels.
// A multiply expands to 12 operations and 4 extra label jumps. bitlen to 7 and 2.
assert.ok(countExpanded<=256);assert.equal(muls,2);assert.equal(lens,2);
log('Receiver expanded instruction-site upper bound:',countExpanded,'<= 256');


return instructions;
}
const instructions=await verifyDescription();
// Bind the 42 GEOMETRY literals to their formulas (GEOMETRY-LITERALS.md); no pin, hash or
// generator comparison is involved.
await checkGeometryLiterals({moduleOf,program,U,isa,rows,kernelGeometry:{clocks:kernelClocks,geometry:kernelGeometry}});
runKernel(instructions,slots);
console.log('All comparisons above hold.');
