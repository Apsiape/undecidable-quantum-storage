import assert from 'node:assert/strict';
import { compileReader } from './receiver-machine.mjs';
import { makeWorkEncoding } from './receiver-replicas.mjs';
import { parameters, short, long, geometryRatio, degree, dMoment, offsets, baseWidth, prefix, redundancy } from './selector/instance.mjs';

const { w, bh, vh, sh, mh, n0 } = parameters;
const J = degree + 1n, X = 1n << 100n;
const bits = n => BigInt(n.toString(2).length);
const max = (...items) => items.reduce((p, q) => p > q ? p : q);
function pass(name, condition) { assert.ok(condition, name); console.log('PASS', name); }
function show(name, value) { console.log(name + ' = ' + value); }
pass('least Rgeom = 2 and least dMoment = 5 from P<T, T+2<2^(2w), P=5*2^w', geometryRatio === 2n && dMoment === 5n && 4n < 25n);
for (const [label, a] of [['short', short], ['long', long]]) {
  const nativeD = 12n * a.rho + 11n;
  show(label + ' rho, compiled D, native auxiliary D, M', [a.rho,a.D,nativeD,a.M].join(', '));
  pass(label + ' compiled tree margin, center moment and rank tail', a.D === 2n*dMoment*a.rho + 20n &&
    a.M-2n*a.rho >= 2n*J*a.D+20n && a.M >= 2n*(dMoment+1n)*a.rho+20n && a.D > dMoment*a.rho);
  pass(label + ' separate native tree and radius margins (native packing degree plus one <= 100)', nativeD > 12n*a.rho + 10n &&
    a.M > 100n*(nativeD+3n)+2n*a.rho && a.M > 8n*a.rho && a.M > 2n*(4n*a.rho+2n));
}
pass('counts and odd majorities', short.rho === 38n && long.rho === (bh+7n)*geometryRatio+2n &&
  bh>20n && sh%2n===1n && mh%2n===1n && baseWidth>=mh+4n && baseWidth>=2n*w+8n && baseWidth>=8192n);
pass('reader, refresh, replica, majority powers (integer numerators)', sh+1n===4n*short.M+86n &&
  bh-7n===short.M+13n && vh-8n===short.M+12n && mh+1n===20n*long.M+402n);
show('bRefresh, vRep, sRead, mCh, baseWidth', [bh,vh,sh,mh,baseWidth].join(', '));
pass('prefix area and redundancy', prefix>2n*(bh+6n)+4n && redundancy+1n-prefix===long.M+6n);
show('Cpref, hRed, BRed', [prefix,redundancy,4n*redundancy+3n].join(', '));
const roles = 1n + mh*(bh+2n + (2n*vh-1n) + sh*(18n+3n*59n));
pass('last work replica, unused endpoint, stride/radius', offsets.D === roles+1n && offsets.r===2n*offsets.D-1n &&
  offsets.receiverBase(mh-1n,sh-1n)+194n===offsets.D-2n && offsets.assign(offsets.D-1n)===null &&
  offsets.assign(offsets.D-2n).kind==='work' && offsets.assign(0n).kind==='data');
show('Dstride, r0', [offsets.D,offsets.r].join(', '));
const reader=compileReader(w,n0), count=BigInt(Object.keys(reader.rows).length), work=makeWorkEncoding(reader);
pass('offset launch and product work encoding', n0.toString(2)==='11110100001001000000' &&
  reader.launchStates===21 && reader.routineStates===552 && count===573n && 2n*(2n*bits(n0)+1n)===82n &&
  work.cardinality===16n**26n*9n*32n*(1n+2n*count));
show('Swork',work.cardinality);
pass('all bins, bootstrap and paint extent before physical scaling', 3n*n0>=bits(2048n*w) && 3n*n0>=100n &&
  X>=100n*w && 4n*w>=2n*w+1n && 8n*w>3n*w+6n && w>=bits(w/5n+12n));
pass('reader fit, binary logarithm induction bases for every x>=2^100', X>22n+2n*101n &&
  X/2n>80n+2n*101n && (X-1n)>8n*(5n+2n*101n) && X/2n>103n && X>21n);
pass('individual reader and forgetting group prefactors',3n*11n*8n*(1n<<89n)<1n<<98n &&
  3n*41n*32n*(1n<<89n)<1n<<101n);
const resetBits=bits((64n*offsets.r+1n)*roles)+110n;
const shortBits=max(sh+100n*((sh+1n)/2n)+bits(9n*mh),9n+bits(mh)+3n*vh,10n+bits(mh));
const longBits=max(3n*mh,bits(32n*mh));
show('upper bounds on binary logs: reset, short, long', [resetBits,shortBits,longBits].join(', '));
pass('forgetting product <1/2 and each short/long fixed prefactor <1/p', 2n*(resetBits+1n)<X &&
  max(shortBits,longBits,long.M+6n)<X && X>6n);
pass('native raw, rank cover and geometric series margins', X>16n*(16n+56n*w) && X>24n*w+4n &&
  100n*w>4n*(8n*w+11n+2n*bits(w)) && bits(bh+8n)+101n<X &&
  17n*X>101n*(w+3n) && (bh-11n)*X>101n*(w+3n) &&
  (1n<<98n)>100n*(12n*short.rho+14n) && (12n*short.rho+11n)*(1n<<100n)>100n*(12n*long.rho+14n) &&
  8n*w+3n<X && X>16n*4n);
pass('compiled radius slack, covering degree, full threshold band', short.rho-17n*geometryRatio>=1n &&
  long.rho-(bh+6n)*geometryRatio>=1n && 20n**2n<degree && 2n*8n===16n);

// U bounds the binary logs of the fixed products and reciprocal tolerances. The resulting padding
// formula illustrates one sufficient explicit choice; the theorem uses only a sufficiently late
// tail (proofs/SELECTOR.md, 'Late bins').
// logB bounds ceil(log2(max(Pc,Tc))). Neither argument is a physical table size.
export function compiledCutoff(rawDegreePlusOne, U, logB) {
  const j=BigInt(rawDegreePlusOne), u=BigInt(U), B=BigInt(logB);
  assert.ok(j>=1n && u>=1n && B>=1n);
  const es=2n*J*short.D+20n, el=2n*J*long.D+20n;
  const x=1n+max(X, 2n*(j+1n)*u, (J+2n)*(u+3n), 8n*j*(dMoment*B+3n*u+12n),
    B*bits(4n*j*es), B*(1n+bits(el)), dMoment*B+3n*u+12n);
  assert.ok(x>2n*(j+1n)*u && x>(J+1n)*(u+1n));
  assert.ok(17n*x>B*bits(4n*j*es) && (bh-11n)*x>B*(1n+bits(el)));
  assert.ok(x>8n*j*(dMoment*B+3n*u+10n));
  for (const a of [short,long]) {
    assert.ok((a.M-2n*dMoment*a.rho)*x>6n*u+16n);
    assert.ok((a.D-dMoment*a.rho)*x>dMoment*B+3n*u+10n);
  }
  const required=bits(x);
  const pad=(required>3n*(n0+1n) ? (required-3n*(n0+1n)+5n)/6n : 0n);
  assert.ok(3n*(2n*pad+1n+n0)>=required);
  return { x, pad };
}
for (const [j,u,B] of [[1n,1n,2n*w],[100003n,3000000n,2n*w],[1n<<200n,1n<<300n,2n*w]]) {
  compiledCutoff(j,u,B);
}
console.log('PASS three instantiations of the postcompile padding bound (an illustration; the theorem uses only a sufficiently late tail, proofs/SELECTOR.md)');
