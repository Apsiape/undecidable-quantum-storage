// The numbered guarded commands below are the structural native rule. All reads
// are old values. Signed addresses and dates are mathematical integers (BigInt).
// Each return selects the first matching guard. A returned patch is simultaneous.
// The kernel interface exposes kind (0 Dead, 1 ordinary, 2/3 left/right birth,
// 4 successful ballot). The caller supplies the remaining tuple actions in G16.
const mod = (n,d) => (n%d+d)%d;
const bit = BigInt;
const clear = {active:0n,leftLane:0n,rightLane:0n,fromLeft:0n,fromRight:0n};

// G1. Clock (left 201..656, right 781..1236, center 1840..2653).
// A donor needs only the distinction provisional / attack / neither.
export function instruction(g,t) {
  const fine = t % g.H0, handle = t % g.d0 / g.H0, cycle = t/g.d0;
  if (fine===0n) return {op:1};                         // Purge initialize
  if (fine<=g.q) return {op:2};                         // propagate
  if (fine<=2n*g.q) return {op:3};                      // kill
  if (handle===0n) return {op:4};                       // Temp reset
  if (handle<=g.B) return {op:5};                       // provisional
  if (handle<=2n*g.B) return {op:6};                    // retire
  if (handle!==2n*g.A+3n) return {op:0};                // idle
  if (t<g.s0) return {op:cycle%(3n*g.v)<2n*g.v?7:8};   // attack/withdraw
  // G2. Shrink, repetition and ballot (2296..2653). Half-open dates.
  let k=(t-g.s0)/g.d0;
  for (const [depth,length] of [g.q*g.J0,2n*g.P*g.q,2n*g.P*g.q].entries()) {
    if (k<length) return k%g.q===g.q-1n ? {op:9,depth:bit(depth)} : {op:0};
    k-=length;
  }
  if (t===g.T-1n) return {op:10};
  k-=4n*g.w**6n;
  for (let repeat=0n;repeat<3n;repeat++) {
    if (0n<=k && k<g.C) return {op:11,repeat,repeatOffset:k};
    k-=g.C+g.P;
  }
  return {op:0};
}

// G3. Directed bond and strict gate (1351..1734 and 1735..1839).
function bond(a,b,P) {
  if (!a || !b || a.tau!==b.tau || mod(b.pi-a.pi,P)!==1n) return [0n,0n];
  if (b.pi===a.pi+1n) return [2n,bit(a.pi>=0n && b.pi<P)];
  return [bit(2n*a.pi>P && 2n*b.pi<P),0n];
}

export function nativeRule(g,[l,c,r]) {
  const {P,T,s0,M,d}=g, bias=11n*P/10n;
  // G4. Halt is resolved in the preamble before entry. On a vacant center,
  // try the following bids in order (179..200,657..760,761..780,1237..1350).
  if (!c) {
    for (const [a,b,dx,kind] of [[l,r,1n,2n],[r,l,-1n,3n]]) {
      if (!a || (b && b.tau!==a.tau)) continue;
      const p=a.pi+dx, home=0n<=p && p<P, op=instruction(g,a.tau).op;
      if (p < -bias || p>=21n*P/10n) continue;
      if (!(op===5 && (a.tau<s0 || home)) && !(op===7 && !home)) continue;
      return {kind,tau:(a.tau+1n)%T,address:bias+(a.tau<s0?p:mod(p,P)),
        cn:0n,temp:bit(op===5),...clear};
    }
    return {kind:0n};
  }
  const [gl,sl]=bond(l,c,P), [gr,sr]=bond(c,r,P);
  const ins=instruction(g,c.tau), op=ins.op, p=c.pi;
  let cn=c.cn,temp=c.temp;
  // G5. Purge (2682..2752; 2654..2681 copy the decode fields, Cn, Temp and liveOutputs).
  if (op===1) cn=1n;
  if (op===2 && (gl<2n || !l.cn)) cn=0n;
  if (op===3 && !c.cn && gr<2n) return {kind:0n};
  // G6. Reset and provisional removal (2753..2829).
  if (op===4) temp=0n;
  if (op===6 && c.temp && ((!gl && p!==0n) || (!gr && p!==P-1n))) return {kind:0n};
  // G7. Withdrawal and Shrink (2830..2973).
  if (op===8 && ((!gl && p<0n) || (!gr && p>=P))) return {kind:0n};
  if (op===9 && ((!gl && p>3n*ins.depth*g.A) ||
                 (!gr && P-1n-p>3n*ins.depth*g.A))) return {kind:0n};
  // G8. Ballot (2974..2994): branch on the OLD active bit.
  if (op===10) return c.active ? {kind:4n,tau:0n,address:bias+mod(p,P),cn,temp,...clear} : {kind:0n};
  // G9. Advance ordinary, exporting precisely the live dispatcher inputs
  // (2654..2681,2995..3041). The dispatcher only distinguishes op 11.
  const result={kind:1n,tau:(c.tau+1n)%T,address:bias+(c.tau<s0-1n?p:mod(p,P)),
    cn,temp,gradeLeft:gl,gradeRight:gr,strictLeft:sl,strictRight:sr,
    repeating:bit(op===11)};
  if (op===11) Object.assign(result,{repeat:ins.repeat,repeatOffset:ins.repeatOffset});
  const v=c.tau-g.verifyStart;
  // G10. Hold then reset (3042..3087).
  if (v<0n) return {...result,...Object.fromEntries(Object.keys(clear).map(k=>[k,c[k]]))};
  if (v===0n) return {...result,...clear,active:bit(c.liveOutputs>=2n)};
  const phase=(v-1n)%(M+1n);
  // G11. Inject (3088..3229).
  if (phase===0n) return {...result,...clear,active:c.active,rightLane:c.active,leftLane:c.active};
  // G12. Shift, saturate and activate (3230..3330).
  const rightLane=sl?l.rightLane:0n, leftLane=sr?r.leftLane:0n;
  const a=c.fromLeft+rightLane,b=c.fromRight+leftLane;
  return {...result,rightLane,leftLane,fromLeft:a>M?M:a,fromRight:b>M?M:b,
    active:bit(!!c.active || (phase===M && (a>4n*d || b>4n*d)))};
}

// Complete the represented step by composition. S is the packet grammar
// (parse returns a literal record or null; publish(null) is all message-empty).
// Q is the promotion of Section 3.5 and U.json; R is the old-triple patch
// specified by repetition.json and typed-tape.json. They are stated below as the
// numbered guarded commands S1-S7, Q1-Q3, R0-R16 and E1-E4; guardedSubroutines()
// returns them as the arguments S, Q, R; kernel-check.mjs evaluates the projection
// nativeRule on the kernel.
// In this mathematical interface all numeric state fields are BigInt.
export function representedStep(g,packets,latches,S,Q,R) {
  // G13 [3331..3831,44389..44391]. Test promotion before consulting packets.
  const promoted=Q(latches);
  if(promoted.halted)return S.publish(null);
  // G14 [3832..16219]. Failure or canonical neutral denotes Dead per bank.
  const triple=packets.map(p=>S.parse(p));
  const banks=triple.map(x=>x && {...x,liveOutputs:BigInt(x.outputs.filter(l=>l!==null).length)});
  const k=nativeRule(g,banks),c=triple[1];
  if(k.kind===0n)return S.publish(null);
  const pi=k.address-11n*g.P/10n;
  const patch={pi,tau:k.tau,cn:k.cn,temp:k.temp,...Object.fromEntries(Object.keys(clear).map(f=>[f,k[f]]))};
  let next;
  // G15 [16220..38745]. Restrict the elementary program to a repetition hit.
  if(k.kind===1n) {
    next={...c,...patch};
    if(k.repeating && k.repeatOffset<g.total)
      Object.assign(next,R(triple,k.repeat,k.repeatOffset,promoted));
  } else {
    // G16 [38746..41808]. Birth selects a neutral letter at the within-fifth
    // coordinate. Ballot selects an equal pair, else the first live letter.
    let X;
    if(k.kind===4n) {
      const [a,b,d]=c.outputs,eq=(x,y)=>x===null||y===null?x===y:x[0]===y[0]&&x[1]===y[1];
      X=(eq(a,b)||eq(a,d)?a:eq(b,d)?b:a??b??d)??[1,0n];
    } else X=S.neutralLetter(mod(pi,g.P0));
    next={...S.defaults(),...patch,X};
  }
  // G17 [41809..44391]. Live discriminant and the body/padding grammar.
  return S.publish(next);
}

// ===========================================================================
// The subroutines S, Q, R of G13-G17 as numbered guarded commands (written from
// Sections 3.3 and 3.5, serializer.json, repetition.json and typed-tape.json).
// Letters are null (message-empty) or [tag, word], tag a Number in 1..5, word a
// BigInt. Every other numeric field is a BigInt. h is the executing (lower) word
// width; represented words have width 2h; packet letters carry h-bit words.
// Bracketed numbers are the rows of the listing; EVALUATOR-PROOF.md maps each
// command to its rows and gives the per-case argument.
// ===========================================================================
const bl=x=>x===0n?0n:BigInt(x.toString(2).length);
const eqLetter=(x,y)=>x===null||y===null?x===y:x[0]===y[0]&&x[1]===y[1];

// S0. The 22 fields in order (serializer.json; construction.tex:82-84). A scalar
// of domain size s takes bitlength(s-1) bit letters; a word takes a low and a
// high letter; a letter takes 3 bit letters (its tag code) and a word.
export const LAYOUT=[
  {name:'tau',type:'scalar',size:'T'},{name:'pi',type:'scalar',size:'16P0'},
  {name:'X',type:'letter',required:true},{name:'cn',type:'scalar',size:'2'},{name:'temp',type:'scalar',size:'2'},
  {name:'inputs',type:'letter',count:3},{name:'outputs',type:'letter',count:3},{name:'mail',type:'letter',count:2},
  {name:'Y',type:'letter'},{name:'validationLetter',type:'letter',count:2},
  {name:'validationBit',type:'scalar',size:'2',count:2},{name:'invalid',type:'scalar',size:'2'},
  {name:'tape.head',type:'scalar',size:'Q'},{name:'tape.flags',type:'scalar',size:'F'},
  {name:'tape.words',type:'word',count:8},{name:'external',type:'word',count:3},{name:'parameter',type:'word',count:9},
  {name:'active',type:'scalar',size:'2'},{name:'rightLane',type:'scalar',size:'2'},{name:'leftLane',type:'scalar',size:'2'},
  {name:'fromLeft',type:'scalar',size:'M+1'},{name:'fromRight',type:'scalar',size:'M+1'}];

export function packetGrammar(g,h) {
  const half=1n<<BigInt(h), bias=11n*g.P/10n;
  const sizes={T:g.T,'16P0':16n*g.P0,'2':2n,Q:g.Q??44392n,F:10368n,'M+1':g.M+1n};
  // S1. Positions of the body: the discriminant bit, then every field in order.
  const shape=['bit'];
  for(const f of LAYOUT)for(let i=0;i<(f.count??1);i++){
    if(f.type==='scalar')for(let j=0n;j<bl(sizes[f.size]-1n);j++)shape.push('bit');
    else {if(f.type==='letter')shape.push('bit','bit','bit');shape.push('low','high');}
  }
  const J=BigInt(shape.length), start=(g.P0-J)/2n;         // body offset in a packet
  // S2. Writer: the J letters of a live tuple. Bits least significant first,
  // R1 [2,bit], R2 [2+bit,0]; a word w as [4, w mod 2^h], [5, floor(w/2^h)].
  function body(x) {
    const digit=b=>g.lowBit?[2,b]:[2+Number(b),0n];
    const out=[digit(1n)];
    const bits=(v,n)=>{for(let j=0n;j<n;j++)out.push(digit(v>>j&1n));};
    const word=v=>out.push([4,v%half],[5,v/half]);
    for(const f of LAYOUT){
      const vals=f.count?x[f.name]:[x[f.name]];
      for(const v of vals){
        if(f.type==='scalar')bits(f.name==='pi'?v+bias:v,bl(sizes[f.size]-1n));
        else if(f.type==='word')word(v);
        else {bits(v===null?0n:BigInt(v[0]),3n);word(v===null?0n:v[1]);}
      }
    }
    return out;
  }
  // S3. Parser of one supplied bank {invalid, letters}: letters are the J body
  // letters; invalid is the gathered validation bit read by TAG 4+i.
  //  S3.1 invalid = 1                                  -> Dead
  //  S3.2 a bit position needs the digit form in S2; a word needs [4, w] (low), [5, w] (high); any
  //       other letter, message-empty included        -> Dead
  //  S3.3 discriminant bit 0                           -> Dead (canonical neutral too)
  //  S3.4 scalar code >= its domain size               -> Dead
  //  S3.5 letter code >= 6; code 0 with a nonzero word; code 0 for X -> Dead
  //  S3.6 otherwise the literal tuple (pi = code - 11P/10).
  const DEAD=Symbol('dead');
  function parse({invalid,letters}) {
    if(invalid)return null;
    let i=0;
    const take=()=>letters[i++]??null;
    const bit=()=>{const l=take();if(g.lowBit){if(!l||l[0]!==2||(l[1]!==0n&&l[1]!==1n))throw DEAD;return l[1];}if(!l||l[1]!==0n||(l[0]!==2&&l[0]!==3))throw DEAD;return BigInt(l[0]-2);};
    const bits=n=>{let v=0n;for(let j=0n;j<n;j++)v|=bit()<<j;return v;};
    const word=()=>{const a=take(),b=take();if(!a||a[0]!==4||!b||b[0]!==5)throw DEAD;return a[1]+b[1]*half;};
    try {
      if(bit()!==1n)return null;
      const x={};
      for(const f of LAYOUT){
        const vals=[];
        for(let k=0;k<(f.count??1);k++){
          if(f.type==='scalar'){const v=bits(bl(sizes[f.size]-1n));if(v>=sizes[f.size])throw DEAD;vals.push(f.name==='pi'?v-bias:v);}
          else if(f.type==='word')vals.push(word());
          else {const code=bits(3n);if(code>=6n)throw DEAD;const w=word();
            if(code===0n){if(f.required||w!==0n)throw DEAD;vals.push(null);}else vals.push([Number(code),w]);}
        }
        x[f.name]=f.count?vals:vals[0];
      }
      return x;
    } catch(e){if(e===DEAD)return null;throw e;}
  }
  // S4. Neutral type at a within-packet offset o: Pad (1) outside the body,
  // else 2 (bit), 4 (low) or 5 (high). The neutral letter is [type, 0].
  const neutralType=o=>o<start||o>=start+J?1:{bit:2,low:4,high:5}[shape[Number(o-start)]];
  const neutralLetter=o=>[neutralType(o),0n];
  // S5. Local validity of a letter at offset o: live, and its tag is the type
  // R1 scalar words are 0 or 1 at fixed tag 2; R2 uses tag 2 or 3 on zero. Pad carries zero.
  function localValid(o,l) {
    if(l===null)return false;
    const t=neutralType(o);
    if(t===2 && g.lowBit)return l[0]===2&&(l[1]===0n||l[1]===1n);
    if(t===2)return (l[0]===2||l[0]===3)&&l[1]===0n;
    return l[0]===t&&(t>=4||l[1]===0n);
  }
  // S6. The cleared tuple: letters empty, words and scalars zero.
  function defaults() {
    const x={};
    for(const f of LAYOUT){const v=f.type==='letter'?null:0n;x[f.name]=f.count?Array(f.count).fill(v):v;}
    return x;
  }
  // S7. Publication: Dead -> result flag 0; live -> result flag 1 and the body
  // on the output track. (FORM, command R16, then makes the packet.)
  const publish=x=>x===null?{live:0n,body:null}:{live:1n,body:body(x)};
  return {shape,J,start,body,parse,neutralType,neutralLetter,localValid,defaults,publish,sizes};
}

// Q. Promotion at the executing width h [3503..3819]. latches = the twelve LATCH
// words [z0, z1, z2, mode, mask, threshold, head, state, plane1, plane|, plane$,
// plane@]. Returns halted, or the nine promoted words (width 2h) and z'.
//  Q1 mode = 2                                        -> halted
//  Q2 mode = 0 (SEARCH): f = popcount((z0 xor z1) and (z1 xor z2));
//     f > threshold -> LOCKED, mask 0, threshold 0, head 1, state = initial,
//                      plane1 = mask, other planes 0; z' = 0
//     otherwise     -> mask' = mask or (mask+1) at width 2h, all else kept; z' = z0
//  Q3 any other mode (LOCKED): a = index of the (last) plane meeting head, 0 if
//     none; (next, write, dir) = U row 5*state + a (zero beyond the table);
//     next = halt -> halted; else state = next; every plane loses the head bit,
//     plane `write` gains it; dir 1: head/2 unless head = 1; dir 2: 2*head at
//     width 2h; z' = 0.
export function promotion(h,Urows,U_initial,U_halt) {
  const m=(1n<<BigInt(h))-1n, top=1n<<BigInt(h);
  const pop=x=>{let c=0n;for(;x;x&=x-1n)c++;return c;};
  return latches=>{
    const [z0,z1,z2,mode,mask,thr,head,state,...planes]=latches;
    if(mode===2n)return {halted:true};
    if(mode===0n){
      if(pop((z0^z1)&(z1^z2))>thr)
        return {halted:false,lambda:[1n,0n,0n,1n,U_initial,mask,0n,0n,0n],z:0n};
      const t=(mask+1n)&m;
      return {halted:false,lambda:[0n,(mask|t)+(t===0n?top:0n),thr,head,state,...planes],z:z0};
    }
    let a=0n;planes.forEach((p,i)=>{if((p&head)!==0n)a=BigInt(i+1);});
    const index=(5n*state+a)&m;
    const [next,write,dir]=index<BigInt(Urows.length)?Urows[Number(index)]:[0n,0n,0n];
    if(next===U_halt)return {halted:true};
    const written=planes.map((p,i)=>(p&(m^head))|(write===BigInt(i+1)?head:0n));
    let headNext=head;
    if(dir===1n&&head!==1n)headNext=head>>1n;
    if(dir===2n){const lo=(head<<1n)&m;headNext=lo+(lo===0n?top:0n);}
    return {halted:false,lambda:[mode,mask,thr,headNext,next,...written],z:0n};
  };
}

// R0. The plan of one repetition (repetition.json; construction.tex:86-93): 53
// elementary cases in this order, with their lengths in Main cycles. An input
// route from supplier s' in {-1,0,1} and fifth f in {1,2,3} goes to fifth 2+s',
// bank f-1, displacement k = 2-4s'-f; an output route from fifth 2 to fifth f'
// has k = f'-2. A route with k != 0 is inject (1), shift (|k| P0), overwrite (1);
// k = 0 is one local assignment. The offset o of a repetition Main selects the
// case containing o, with local offset o' (G15 calls R only when o < total).
export function repetitionPlan(g) {
  const plan=[{op:'empty_output',n:1n}];
  const route=(dir,r)=>r.k===0?plan.push({op:'route_local',dir,r,n:1n}):plan.push(
    {op:'inject',dir,r,n:1n},{op:'shift',dir,r,n:BigInt(Math.abs(r.k))*g.P0},{op:'overwrite',dir,r,n:1n});
  for(const s of [-1,0,1])for(const f of [1,2,3])route('input',{supplier:s,source:f,dest:2+s,bank:f-1,k:2-4*s-f});
  plan.push({op:'vote_validate',n:1n},{op:'validate_or',n:g.P0});
  route('gather',{source:1,dest:2,k:1});route('gather',{source:3,dest:2,k:-1});
  plan.push({op:'init_tape',n:1n},{op:'load',n:1n},{op:'load_shift',n:2n},{op:'eval',n:g.E},
    {op:'result_flag',n:g.P0},{op:'form_result',n:1n});
  for(const f of [0,1,2,3,4])route('output',{source:2,dest:f,k:f-2});
  return plan;
}

const PLACES=[1n,6n,36n,216n,1296n,2592n,5184n], RADIX=[6n,6n,6n,6n,2n,2n,2n];
function aluAt(W) {
  const m=(1n<<W)-1n;
  return (op,a,b)=>{switch(op){
    case 'COPY':return a;case 'AND':return a&b;case 'OR':return a|b;case 'XOR':return a^b;
    case 'NOT':return m^a;case 'ADD':return (a+b)&m;case 'SHL':return (a<<1n)&m;case 'SHR':return a>>1n;
    case 'EQ':return BigInt(a===b);case 'LT':return BigInt(a<b);case 'ZERO':return BigInt(a===0n);
    case 'POPCOUNT':{let c=0n;for(let x=a;x;x&=x-1n)c++;return c;}
    default:throw Error('ALU '+op);}};
}

// R1-R16 and E1-E4. Arguments: the old triple [l, c, r] of parsed tuples (c live),
// the repetition index, its offset, and the promoted operands {lambda, z}.
// fifth(x) = floor(pi/P0) for a live x with 0 <= pi < P, else none; off(x) = pi mod P0.
// gl, gr, sl, sr are the grades and strict bits of G3; leftIn = sl and fifth(l) =
// fifth(c), rightIn = sr and fifth(r) = fifth(c). Every read is an old value.
// rom: decoded rows {op, move (0 stay,1 left,2 right), dest, a, b, alu, immediate,
// next, zero}; blocks: the 694 quotation blocks; literals: the 42 geometry values;
// Urows: [next, write, dir] by 5*state+symbol.
export function repetitionSteps({g,h,S,rom,blocks,literals,Urows}) {
  const W=2n*BigInt(h), alu=aluAt(W), u=g.P/2n, plan=repetitionPlan(g);
  const fifth=x=>x&&x.pi>=0n&&x.pi<g.P?x.pi/g.P0:null;
  const word=l=>l===null?0n:l[1], tag=l=>l===null?0n:BigInt(l[0]);
  const put=(arr,i,v)=>{const a=arr.slice();a[i]=v;return a;};
  function vote([a,b,c]) {return eqLetter(a,b)||eqLetter(a,c)?a:eqLetter(b,c)?b:a!==null?a:b;}
  // E1-E3. The intent of one old site x at the represented width.
  function intent(x) {
    if(fifth(x)!==2n||x['tape.head']===0n)return null;                    // E1 no head
    const keep={head:1n,move:0,words:x['tape.words'],flags:x['tape.flags'],invalid:x.invalid};
    if(x['tape.head']===1n)return keep;                                     // E2 reject
    const r=rom[Number(x['tape.head'])-2];                                  // E3 decode
    let head=BigInt(r.next),move=r.move,words=x['tape.words'],flags=x['tape.flags'],invalid=x.invalid;
    const set=v=>{words=put(words,r.dest,v);},A=words[r.a],B=words[r.b];
    switch(r.op){
      case 'PASS':break;
      case 'SET':set(BigInt(r.immediate));break;
      case 'WORD':set(alu(r.alu,A,B));break;
      case 'TEST':if(A===0n)head=BigInt(r.zero);break;
      case 'FLAGS':flags=BigInt(r.immediate);break;
      case 'SEEK':case 'SEEK_WORD':{const target=r.op==='SEEK'?u+BigInt(r.immediate):A;
        if(x.pi!==target){head=x['tape.head'];move=x.pi<target?2:1;}break;}
      case 'PUBLISH':invalid=BigInt(A!==0n);break;
      case 'LATCH':set(r.immediate<3?x.external[r.immediate]:x.parameter[r.immediate-3]);break;
      case 'GEOMETRY':set(literals[r.immediate]);break;
      case 'QUOTE':set(A<BigInt(blocks.length)?blocks[Number(A)]:0n);break;
      case 'TAG':set((flags/PLACES[r.immediate])%RADIX[r.immediate]);break;
      case 'TAG_OUT':if(A>=6n)return keep;flags+=216n*(A-(flags/216n)%6n);break;
      case 'U_TABLE':set(A<BigInt(Urows.length)?Urows[Number(A)][r.immediate]:0n);break;
      default:throw Error('opcode '+r.op);
    }
    return {head,move,words,flags,invalid};
  }
  // E4. Arbitration at the centre: own stationary nonzero head, else a head moving
  // right from the left across a strict bond, else one moving left from the right;
  // the winner's moving words 4, 5, 6 replace the local ones. Local writes stand.
  function evaluate([l,c,r],sl,sr) {
    if(fifth(c)!==2n)return {'tape.head':0n};
    const own=intent(c),fromL=intent(l),fromR=intent(r);
    const local=own??{words:c['tape.words'],flags:c['tape.flags'],invalid:c.invalid};
    let head=0n,words=local.words;
    const moving=src=>{words=words.slice();for(const i of [4,5,6])words[i]=src.words[i];};
    if(own&&own.move===0&&own.head!==0n)head=own.head;
    else if(fromL&&fromL.move===2&&sl&&fromL.head!==0n){head=fromL.head;moving(fromL);}
    else if(fromR&&fromR.move===1&&sr&&fromR.head!==0n){head=fromR.head;moving(fromR);}
    return {'tape.head':head,'tape.words':words,'tape.flags':local.flags,invalid:local.invalid};
  }
  return function R(triple,repeat,offset,promoted) {
    const [l,c,r]=triple, [gl,sl]=bond(l,c,g.P), [gr,sr]=bond(c,r,g.P);
    const fc=fifth(c), leftIn=sl===1n&&fifth(l)===fc, rightIn=sr===1n&&fifth(r)===fc;
    let o=offset,e=null;
    for(const x of plan){if(o<x.n){e=x;break;}o-=x.n;}
    if(!e)return {};
    const {op,dir,r:rt}=e, lane=rt&&rt.k<0?0:1;
    const store=v=>dir==='output'?{outputs:put(c.outputs,Number(repeat),v)}:{inputs:put(c.inputs,rt.bank,v)};
    switch(op){
      // R1. Reset the output bank of this repetition.
      case 'empty_output':return {outputs:put(c.outputs,Number(repeat),null)};
      // R2. k = 0: in the destination fifth, the bank takes the own X (input) or Y (output).
      case 'route_local':return fc===BigInt(rt.dest)?store(dir==='input'?c.X:c.Y):{};
      // R3/R4. Inject: in the source fifth, the lane takes X or Y (gather: lane-1 letter and
      // bit take the lane-0 ones); elsewhere empty (gather: empty letter, invalid bit 1).
      case 'inject':
        if(dir==='gather')return fc===BigInt(rt.source)
          ?{validationLetter:put(c.validationLetter,1,c.validationLetter[0]),validationBit:put(c.validationBit,1,c.validationBit[0])}
          :{validationLetter:put(c.validationLetter,1,null),validationBit:put(c.validationBit,1,1n)};
        return {mail:put(c.mail,lane,fc===BigInt(rt.source)?(dir==='input'?c.X:c.Y):null)};
      // R5/R6. Shift: copy the upstream lane (left neighbour for k > 0, right for k < 0)
      // across a positive grade; otherwise empty (gather: empty and invalid bit 1).
      case 'shift':{
        const up=rt.k>0?l:r, ok=(rt.k>0?gl:gr)>0n;
        if(dir==='gather')return ok
          ?{validationLetter:put(c.validationLetter,1,up.validationLetter[1]),validationBit:put(c.validationBit,1,up.validationBit[1])}
          :{validationLetter:put(c.validationLetter,1,null),validationBit:put(c.validationBit,1,1n)};
        return {mail:put(c.mail,lane,ok?up.mail[lane]:null)};
      }
      // R7/R8. Overwrite in the destination fifth: the bank takes the lane (gather from
      // fifth 1: inputs[0] and invalid take lane 1; from fifth 3: inputs[2] takes it).
      case 'overwrite':
        if(fc!==BigInt(rt.dest))return {};
        if(dir==='gather')return rt.source===1
          ?{inputs:put(c.inputs,0,c.validationLetter[1]),invalid:c.validationBit[1]}
          :{inputs:put(c.inputs,2,c.validationLetter[1])};
        return store(c.mail[lane]);
      // R9. In fifths 1..3: vote the three input banks; lane-0 bit = not locally valid.
      case 'vote_validate':{
        if(fc===null||fc<1n||fc>3n)return {};
        const v=vote(c.inputs);
        return {validationLetter:put(c.validationLetter,0,v),validationBit:put(c.validationBit,0,BigInt(!S.localValid(c.pi%g.P0,v)))};
      }
      // R10. In fifths 1..3: OR the lane-0 bit with same-fifth strict neighbours'.
      case 'validate_or':{
        if(fc===null||fc<1n||fc>3n)return {};
        const v=c.validationBit[0]|(leftIn?l.validationBit[0]:0n)|(rightIn?r.validationBit[0]:0n);
        return {validationBit:put(c.validationBit,0,v)};
      }
      // R11. INIT: head 2 at u only; in fifth 2 the words are the three input words
      // (left record, own vote, right record) and the flags pack their tags and the
      // three invalid bits with coefficients 1, 6, 36, 1296, 2592, 5184; elsewhere
      // zero. Y empty and the result flag (invalid) 0 everywhere.
      case 'init_tape':{
        const in2=fc===2n, ins=in2?[c.inputs[0],c.validationLetter[0],c.inputs[2]]:[null,null,null];
        const flags=in2?tag(ins[0])+6n*tag(ins[1])+36n*tag(ins[2])+
          1296n*c.invalid+2592n*c.validationBit[0]+5184n*c.validationBit[1]:0n;
        return {'tape.head':in2&&c.pi===u?2n:0n,'tape.flags':flags,'tape.words':[...ins.map(word),0n,0n,0n,0n,0n],
          Y:null,invalid:0n};
      }
      // R12. LOAD: at u, u+1, u+2 the external latches become [z', 0, 0]; at u the
      // parameter becomes the promoted lambda'.
      case 'load':{
        if(fc!==2n||c.pi<u||c.pi>u+2n)return {};
        return {external:[promoted.z,0n,0n],...(c.pi===u?{parameter:promoted.lambda.slice()}:{})};
      }
      // R13. Two gathers across the strict right bond: o' = 0 at u, u+1: external[1]
      // takes the right neighbour's external[0]; o' = 1 at u: external[2] takes its
      // external[1]; zero without the bond.
      case 'load_shift':{
        if(fc!==2n)return {};
        if(o===0n&&(c.pi===u||c.pi===u+1n))return {external:put(c.external,1,sr===1n?r.external[0]:0n)};
        if(o===1n&&c.pi===u)return {external:put(c.external,2,sr===1n?r.external[1]:0n)};
        return {};
      }
      // R14. EVAL: one step of the typed word tape (E1-E4).
      case 'eval':return evaluate(triple,sl===1n,sr===1n);
      // R15. In fifth 2: OR the result flag with same-fifth strict neighbours'.
      case 'result_flag':
        if(fc!==2n)return {};
        return {invalid:c.invalid|(leftIn?l.invalid:0n)|(rightIn?r.invalid:0n)};
      // R16. FORM: Y empty unless fifth 2 with result flag 1; then Pad outside the
      // body, else the result tag (flags digit 3) with tape word 3, empty for tag 0.
      case 'form_result':{
        if(fc!==2n||c.invalid===0n)return {Y:null};
        const off=c.pi%g.P0;
        if(off<S.start||off>=S.start+S.J)return {Y:[1,0n]};
        const d=(c['tape.flags']/216n)%6n;
        return {Y:d===0n?null:[Number(d),c['tape.words'][3]]};
      }
      default:throw Error('case '+op);
    }
  };
}

// The arguments S, Q, R of representedStep built from the guarded commands above.
export function guardedSubroutines({g,h,rom,blocks,literals,Urows,U_initial,U_halt}) {
  const S=packetGrammar(g,h);
  return {S,Q:promotion(h,Urows,U_initial,U_halt),R:repetitionSteps({g,h,S,rom,blocks,literals,Urows})};
}
