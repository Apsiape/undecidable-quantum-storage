import { writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { ISA, rowBytes } from './typed-tape.mjs';
import { makeClock, repetitionPlan } from './native-machine.mjs';

export const structuralOps = ['idle', 'purge_init', 'purge_propagate', 'purge_kill',
  'temp_reset', 'provisional', 'retire', 'attack', 'withdraw', 'shrink', 'ballot', 'repetition'];
export const verifyOps = ['hold', 'reset', 'inject', 'shift', 'shift_last'];

const D = 7, A = 4, B = 5;
const code = (list, key) => list.indexOf(key);
const inputFields = ['live', 'tau', 'address', 'cn', 'temp', 'active', 'leftLane', 'rightLane',
  'fromLeft', 'fromRight', 'liveOutputs'];
const outputFields = ['kind', ...inputFields.slice(1), 'gradeLeft', 'gradeRight', 'op', 'shrink',
  'repeat', 'repeatOffset', 'verify'];

export class Assembler {
  constructor() {
    this.rows = [];
    this.markers = {};
    this.slots = [];
    this.ranges = {};
    this.divisions = [];
  }
  slot(name) {
    if (this.slots.includes(name)) throw new Error('duplicate slot ' + name);
    return this.slots.push(name) - 1;
  }
  record(prefix, names) {
    return Object.fromEntries(names.map(name => [name, this.slot(prefix + '.' + name)]));
  }
  here() { return this.rows.length + ISA.firstRow; }
  mark(label) {
    if (Object.hasOwn(this.markers, label)) throw new Error('duplicate label ' + label);
    this.markers[label] = this.here();
  }
  line(op, operands = {}) {
    this.rows.push({ op, next: this.here() + 1, ...operands });
  }
  seek(immediate) { this.line('SEEK', { immediate }); }
  set(dest, immediate) {
    this.seek(dest);
    this.line('SET', { dest: D, immediate });
  }
  word(alu, dest, left, right = left) {
    this.seek(left);
    this.line('WORD', { alu: 'COPY', dest: A, a: D });
    if (['ADD', 'AND', 'OR', 'XOR', 'EQ', 'LT'].includes(alu)) {
      this.seek(right);
      this.line('WORD', { alu: 'COPY', dest: B, a: D });
    }
    this.seek(dest);
    this.line('WORD', { alu, dest: D, a: A, b: B });
  }
  copy(dest, from) { this.word('COPY', dest, from); }
  go(next) { this.line('PASS', { next }); }
  test(src, next, zero) {
    this.seek(src);
    this.line('TEST', { a: D, next, zero });
  }
  block(stem, execute) {
    const prefix = stem + '@' + this.here();
    const first = this.here();
    execute(name => prefix + '.' + name);
    this.ranges[prefix] = [first, this.here() - 1];
  }
  branch(src, ifTrue, ifFalse = null) {
    this.block('branch', label => {
      this.test(src, label('yes'), label(ifFalse ? 'no' : 'end'));
      this.mark(label('yes'));
      ifTrue();
      if (ifFalse) {
        this.go(label('end'));
        this.mark(label('no'));
        ifFalse();
      }
      this.mark(label('end'));
    });
  }
  lower() {
    return this.rows.map(row => {
      const bound = label => {
        if (typeof label !== 'string') return label;
        if (!Object.hasOwn(this.markers, label)) throw new Error('missing label ' + label);
        return this.markers[label];
      };
      return { ...row, next: bound(row.next), ...('zero' in row ? { zero: bound(row.zero) } : {}) };
    });
  }
}

export function structuralProgram(extensions = null) {
  const m = new Assembler();
  m.mark('entry');
  if (extensions) m.go('compactEntry');
  m.mark('structuralEntry');
  const L = m.record('left', inputFields);
  const C = m.record('center', inputFields);
  const R = m.record('right', inputFields);
  const O = m.record('out', outputFields);
  const E = m.record('geometry', [
    'T', 'P', 'q', 'A', 'B', 'H0', 'd0', 's0', 'endShrink0', 'endShrink1', 'sc', 'verifyStart',
    'M', 'threshold', 'bias', 'addrEnd', 'ordinaryEnd', 'wrapMiddle', 'residueShift',
    'growStride', 'growAttackEnd', 'firstRepeat', 'C',
  ]);
  const K = m.record('literal', [
    'zero', 'one', 'two', 'four', 'normalizeAt', 'lastOrdinaryAddress', 'lastClock', 'endKills',
    'endRetires', 'handlesMain', 'maxShrink1', 'maxShrink2', 'epoch', 'firstRepeatEnd', 'secondRepeat',
    'secondRepeatEnd', 'thirdRepeat', 'thirdRepeatEnd',
  ]);
  const cell = name => m.slot(name);
  const gt = (d, a, b) => m.word('LT', d, b, a);
  const lt = (d, a, b) => m.word('LT', d, a, b);
  const eq = (d, a, b) => m.word('EQ', d, a, b);
  const add = (d, a, b) => m.word('ADD', d, a, b);
  const or = (d, a, b) => m.word('OR', d, a, b);
  const and = (d, a, b) => m.word('AND', d, a, b);
  const not = (d, a) => m.word('ZERO', d, a);
  const subScratch = cell('subtract.complement');
  function sub(out, a, b) {
    m.word('NOT', subScratch, b);
    add(subScratch, subScratch, K.one);
    add(out, a, subScratch);
  }
  const division = m.record('division', ['mask', 'half', 'test', 'remainder', 'quotient']);
  function divide(n, den, q, r) {
    const v = division;
    m.block('divmod', label => {
      m.divisions.push({ top: label('lead'), bottom: label('digits') });
      m.set(v.mask, 1);
      m.word('SHR', v.half, n);
      m.mark(label('lead'));
      gt(v.test, v.mask, v.half);
      m.test(v.test, label('clear'), label('extend'));
      m.mark(label('extend'));
      m.word('SHL', v.mask, v.mask);
      m.go(label('lead'));
      m.mark(label('clear'));
      m.set(v.remainder, 0);
      m.set(v.quotient, 0);
      m.mark(label('digits'));
      m.test(v.mask, label('update'), label('done'));
      m.mark(label('update'));
      m.word('SHL', v.remainder, v.remainder);
      m.word('SHL', v.quotient, v.quotient);
      and(v.test, n, v.mask);
      m.branch(v.test, () => add(v.remainder, v.remainder, K.one));
      lt(v.test, v.remainder, den);
      m.branch(v.test, () => {}, () => {
        sub(v.remainder, v.remainder, den);
        add(v.quotient, v.quotient, K.one);
      });
      m.word('SHR', v.mask, v.mask);
      m.go(label('digits'));
      m.mark(label('done'));
      if (q !== null) m.copy(q, v.quotient);
      if (r !== null) m.copy(r, v.remainder);
    });
  }
  function residue(out, address) {
    const n = rx.number;
    add(n, address, E.residueShift);
    divide(n, E.P, null, out);
  }
  const rx = m.record('residues', ['number', 'left', 'center', 'right']);
  const g = m.record('bond', ['a', 'b', 'test', 'successor', 'exact', 'strictLeft', 'strictRight']);
  function bond(x, y, xr, yr, grade, strict) {
    m.block('bond', label => {
      m.set(grade, 0);
      m.set(strict, 0);
      and(g.a, x.live, y.live);
      eq(g.b, x.tau, y.tau);
      and(g.test, g.a, g.b);
      m.test(g.test, label('compare'), label('done'));
      m.mark(label('compare'));
      add(g.a, x.address, K.one);
      eq(g.exact, g.a, y.address);
      m.test(g.exact, label('exact'), label('checkWrap'));
      m.mark(label('exact'));
      m.set(grade, 2);
      lt(g.a, x.address, E.bias);
      lt(g.b, y.address, E.ordinaryEnd);
      not(g.a, g.a);
      and(strict, g.a, g.b);
      m.go(label('done'));
      m.mark(label('checkWrap'));
      gt(g.a, x.address, E.wrapMiddle);
      lt(g.b, y.address, E.wrapMiddle);
      and(g.test, g.a, g.b);
      m.test(g.test, label('residue'), label('done'));
      m.mark(label('residue'));
      add(g.successor, xr, K.one);
      eq(g.test, g.successor, E.P);
      m.branch(g.test, () => m.set(g.successor, 0));
      eq(grade, yr, g.successor);
      m.mark(label('done'));
    });
  }

  const clock = m.record('decode', ['grow', 'slotAge', 'mainRemainder', 'mainCycle', 'handle',
    'op', 'depth', 'index', 'offset', 'test', 'other']);
  function decode(age, fromDonor = false) {
    const v = clock;
    m.block(fromDonor ? 'donor-clock' : 'incumbent-clock', label => {
      m.set(v.op, code(structuralOps, 'idle'));
      m.set(v.depth, 0);
      m.set(v.index, 0);
      m.set(v.offset, 0);
      lt(v.grow, age, E.s0);
      divide(age, E.H0, null, v.slotAge);
      eq(v.test, v.slotAge, K.zero);
      m.test(v.test, label('purgeInit'), label('notInit'));
      m.mark(label('purgeInit'));
      m.set(v.op, code(structuralOps, 'purge_init'));
      m.go(label('end'));
      m.mark(label('notInit'));
      gt(v.test, v.slotAge, E.q);
      m.test(v.test, label('notPropagate'), label('propagate'));
      m.mark(label('propagate'));
      m.set(v.op, code(structuralOps, 'purge_propagate'));
      m.go(label('end'));
      m.mark(label('notPropagate'));
      gt(v.test, v.slotAge, K.endKills);
      m.test(v.test, label('elementary'), label('kill'));
      m.mark(label('kill'));
      m.set(v.op, code(structuralOps, 'purge_kill'));
      m.go(label('end'));

      m.mark(label('elementary'));
      divide(age, E.d0, v.mainCycle, v.mainRemainder);
      divide(v.mainRemainder, E.H0, v.handle, null);
      eq(v.test, v.handle, K.zero);
      m.test(v.test, label('resetTemp'), label('notReset'));
      m.mark(label('resetTemp'));
      m.set(v.op, code(structuralOps, 'temp_reset'));
      m.go(label('end'));
      m.mark(label('notReset'));
      gt(v.test, v.handle, E.B);
      m.test(v.test, label('notProvisional'), label('provisional'));
      m.mark(label('provisional'));
      m.set(v.op, code(structuralOps, 'provisional'));
      m.go(label('end'));
      m.mark(label('notProvisional'));
      gt(v.test, v.handle, K.endRetires);
      m.test(v.test, label('notRetire'), label('retire'));
      m.mark(label('retire'));
      m.set(v.op, code(structuralOps, 'retire'));
      m.go(label('end'));
      m.mark(label('notRetire'));
      eq(v.test, v.handle, K.handlesMain);
      m.test(v.test, label('main'), label('end'));

      m.mark(label('main'));
      m.test(v.grow, label('growth'), label('postGrow'));
      m.mark(label('growth'));
      divide(v.mainCycle, E.growStride, null, v.offset);
      lt(v.test, v.offset, E.growAttackEnd);
      m.branch(v.test, () => m.set(v.op, code(structuralOps, 'attack')),
        () => m.set(v.op, code(structuralOps, 'withdraw')));
      m.go(label('end'));

      m.mark(label('postGrow'));
      // Donor recruitment can only use a provisional handle or Grow attack.
      if (!fromDonor) {
        lt(v.test, age, E.sc);
        m.test(v.test, label('shrink'), label('computation'));
        m.mark(label('shrink'));

        // Every previous section is a whole multiple of q except Grow.
        // Reduce the difference from the first Shrink date instead.
        divide(E.s0, E.d0, v.other, null);
        sub(v.other, v.mainCycle, v.other);
        divide(v.other, E.q, null, v.offset);
        add(v.offset, v.offset, K.one);
        eq(v.test, v.offset, E.q);
        m.test(v.test, label('activeShrink'), label('end'));
        m.mark(label('activeShrink'));
        m.set(v.op, code(structuralOps, 'shrink'));
        lt(v.test, age, E.endShrink0);
        m.test(v.test, label('end'), label('shrinkNonzero'));
        m.mark(label('shrinkNonzero'));
        lt(v.test, age, E.endShrink1);
        m.branch(v.test, () => m.set(v.depth, 1), () => m.set(v.depth, 2));
        m.go(label('end'));

        m.mark(label('computation'));
        eq(v.test, age, K.lastClock);
        m.test(v.test, label('ballot'), label('notBallot'));
        m.mark(label('ballot'));
        m.set(v.op, code(structuralOps, 'ballot'));
        m.go(label('end'));
        m.mark(label('notBallot'));
        const intervals = [[E.firstRepeat, K.firstRepeatEnd], [K.secondRepeat, K.secondRepeatEnd],
          [K.thirdRepeat, K.thirdRepeatEnd]];
        for (let i = 0; i < intervals.length; i++) {
          const [first, last] = intervals[i];
          lt(v.test, v.mainCycle, first);
          m.test(v.test, label('end'), label('try' + i));
          m.mark(label('try' + i));
          lt(v.test, v.mainCycle, last);
          m.branch(v.test, () => {
            m.set(v.op, code(structuralOps, 'repetition'));
            m.set(v.index, i);
            sub(v.offset, v.mainCycle, first);
            m.go(label('end'));
          });
        }
      }
      m.mark(label('end'));
    });
  }

  const t = m.record('temporary', ['a', 'b', 'c', 'd', 'flag', 'normalized', 'maxDepth', 'agePlus']);
  const is = (dest, source, value) => {
    m.set(t.d, value);
    eq(dest, source, t.d);
  };
  const isOp = name => is(t.flag, clock.op, code(structuralOps, name));
  function advance(age) {
    add(t.agePlus, age, K.one);
    eq(t.flag, t.agePlus, E.T);
    m.branch(t.flag, () => m.set(t.agePlus, 0));
    m.copy(O.tau, t.agePlus);
  }

  // Entry convenes at the anchor. All slots except inputs and geometry may
  // contain arbitrary word values. The caller owns the halt guard; this
  // kernel receives the unhalted case only.
  m.set(K.zero, 0);
  m.set(K.one, 1);
  m.set(K.two, 2);
  m.set(K.four, 4);
  sub(K.normalizeAt, E.s0, K.one);
  sub(K.lastClock, E.T, K.one);
  sub(K.lastOrdinaryAddress, E.ordinaryEnd, K.one);
  add(K.endKills, E.q, E.q);
  add(K.endRetires, E.B, E.B);
  add(K.handlesMain, E.A, E.A);
  add(K.handlesMain, K.handlesMain, K.two);
  add(K.handlesMain, K.handlesMain, K.one);
  add(K.maxShrink1, E.A, E.A);
  add(K.maxShrink1, K.maxShrink1, E.A);
  add(K.maxShrink2, K.maxShrink1, K.maxShrink1);
  add(K.epoch, E.M, K.one);
  add(K.firstRepeatEnd, E.firstRepeat, E.C);
  add(K.secondRepeat, K.firstRepeatEnd, E.P);
  add(K.secondRepeatEnd, K.secondRepeat, E.C);
  add(K.thirdRepeat, K.secondRepeatEnd, E.P);
  add(K.thirdRepeatEnd, K.thirdRepeat, E.C);
  for (const slot of Object.values(O)) m.set(slot, 0);

  m.test(C.live, 'incumbent', 'tryLeft');
  function bid(from, other, left) {
    const next = left ? 'tryRight' : 'end';
    m.block('bid', label => {
      m.test(from.live, label('liveDonor'), next);
      m.mark(label('liveDonor'));
      eq(t.a, from.tau, other.tau);
      not(t.b, other.live);
      or(t.flag, t.a, t.b);
      m.test(t.flag, label('sameClock'), next);
      m.mark(label('sameClock'));
      decode(from.tau, true);
      // Left move from code 0 would wrap the word. addrEnd rejects it.
      if (left) add(t.normalized, from.address, K.one);
      else sub(t.normalized, from.address, K.one);
      lt(t.flag, t.normalized, E.addrEnd);
      m.test(t.flag, label('legal'), next);
      m.mark(label('legal'));
      lt(t.a, t.normalized, E.bias);
      lt(t.b, t.normalized, E.ordinaryEnd);
      not(t.b, t.b);
      or(t.c, t.a, t.b); // outside ordinary
      isOp('provisional');
      m.test(t.flag, label('provisional'), label('checkAttack'));
      m.mark(label('provisional'));
      not(t.flag, t.c);
      or(t.flag, t.flag, clock.grow);
      m.test(t.flag, label('temp'), next);
      m.mark(label('temp'));
      m.set(O.temp, 1);
      m.go(label('accept'));
      m.mark(label('checkAttack'));
      isOp('attack');
      and(t.flag, t.flag, t.c);
      m.test(t.flag, label('accept'), next);
      m.mark(label('accept'));
      // An accepted ordinary bid is already inside the ordinary home.
      m.copy(O.address, t.normalized);
      m.set(O.kind, left ? 2 : 3);
      advance(from.tau);
      m.go('end');
    });
  }

  m.mark('tryLeft'); bid(L, R, true);
  m.mark('tryRight'); bid(R, L, false);
  m.mark('incumbent');
  residue(rx.left, L.address);
  residue(rx.center, C.address);
  residue(rx.right, R.address);
  bond(L, C, rx.left, rx.center, O.gradeLeft, g.strictLeft);
  bond(C, R, rx.center, rx.right, O.gradeRight, g.strictRight);
  decode(C.tau);
  m.copy(O.op, clock.op);
  m.copy(O.shrink, clock.depth);
  m.copy(O.repeat, clock.index);
  m.copy(O.repeatOffset, clock.offset);
  m.copy(O.cn, C.cn);
  m.copy(O.temp, C.temp);
  m.copy(O.liveOutputs, C.liveOutputs);

  isOp('purge_init');
  m.branch(t.flag, () => m.set(O.cn, 1));
  isOp('purge_propagate');
  m.branch(t.flag, () => {
    lt(t.a, O.gradeLeft, K.two);
    not(t.b, L.cn);
    or(t.flag, t.a, t.b);
    m.branch(t.flag, () => m.set(O.cn, 0));
  });
  isOp('purge_kill');
  m.branch(t.flag, () => {
    not(t.a, C.cn);
    lt(t.b, O.gradeRight, K.two);
    and(t.flag, t.a, t.b);
    m.branch(t.flag, () => m.go('end'));
  });
  isOp('temp_reset');
  m.branch(t.flag, () => m.set(O.temp, 0));
  isOp('retire');
  m.branch(t.flag, () => {
    not(t.a, O.gradeLeft);
    eq(t.b, C.address, E.bias);
    not(t.b, t.b);
    and(t.a, t.a, t.b);
    not(t.b, O.gradeRight);
    eq(t.c, C.address, K.lastOrdinaryAddress);
    not(t.c, t.c);
    and(t.b, t.b, t.c);
    or(t.flag, t.a, t.b);
    and(t.flag, t.flag, C.temp);
    m.branch(t.flag, () => m.go('end'));
  });
  isOp('withdraw');
  m.branch(t.flag, () => {
    not(t.a, O.gradeLeft);
    lt(t.b, C.address, E.bias);
    and(t.a, t.a, t.b);
    not(t.b, O.gradeRight);
    lt(t.c, C.address, E.ordinaryEnd);
    not(t.c, t.c);
    and(t.b, t.b, t.c);
    or(t.flag, t.a, t.b);
    m.branch(t.flag, () => m.go('end'));
  });
  isOp('shrink');
  m.branch(t.flag, () => {
    m.set(t.maxDepth, 0);
    eq(t.flag, clock.depth, K.one);
    m.branch(t.flag, () => m.copy(t.maxDepth, K.maxShrink1));
    eq(t.flag, clock.depth, K.two);
    m.branch(t.flag, () => m.copy(t.maxDepth, K.maxShrink2));
    // Compare biased endpoints, avoiding all signed arithmetic.
    add(t.b, t.maxDepth, E.bias);
    gt(t.b, C.address, t.b);
    not(t.a, O.gradeLeft);
    and(t.a, t.a, t.b);
    add(t.c, C.address, t.maxDepth);
    lt(t.c, t.c, K.lastOrdinaryAddress);
    not(t.b, O.gradeRight);
    and(t.b, t.b, t.c);
    or(t.flag, t.a, t.b);
    m.branch(t.flag, () => m.go('end'));
  });

  isOp('ballot');
  m.test(t.flag, 'ballot', 'advance');
  m.mark('ballot');
  m.test(C.active, 'ballotLive', 'end');
  m.mark('ballotLive');
  m.set(O.kind, 4);
  add(O.address, rx.center, E.bias);
  m.go('end');

  m.mark('advance');
  m.set(O.kind, 1);
  advance(C.tau);
  gt(t.flag, K.normalizeAt, C.tau);
  and(t.flag, t.flag, clock.grow);
  m.branch(t.flag, () => m.copy(O.address, C.address),
    () => add(O.address, rx.center, E.bias));

  // Fine-tick verifier. Ballot was already handled above.
  const shift = m.record('verifier', ['delta', 'phase', 'last', 'nLeft', 'nRight']);
  lt(t.flag, C.tau, E.verifyStart);
  m.test(t.flag, 'verifyHold', 'verifyCheckReset');
  m.mark('verifyHold');
  for (const key of ['active', 'leftLane', 'rightLane', 'fromLeft', 'fromRight']) m.copy(O[key], C[key]);
  m.go('end');
  m.mark('verifyCheckReset');
  eq(t.flag, C.tau, E.verifyStart);
  m.test(t.flag, 'verifyReset', 'verifyLater');
  m.mark('verifyReset');
  m.set(O.verify, code(verifyOps, 'reset'));
  gt(O.active, C.liveOutputs, K.one);
  m.go('end');
  m.mark('verifyLater');
  sub(shift.delta, C.tau, E.verifyStart);
  sub(shift.delta, shift.delta, K.one);
  divide(shift.delta, K.epoch, null, shift.phase);
  eq(t.flag, shift.phase, K.zero);
  m.test(t.flag, 'verifyInject', 'verifyShift');
  m.mark('verifyInject');
  m.set(O.verify, code(verifyOps, 'inject'));
  for (const key of ['active', 'leftLane', 'rightLane']) m.copy(O[key], C.active);
  m.go('end');
  m.mark('verifyShift');
  eq(shift.last, shift.phase, E.M);
  m.set(O.verify, code(verifyOps, 'shift'));
  m.branch(shift.last, () => m.set(O.verify, code(verifyOps, 'shift_last')));
  and(O.rightLane, g.strictLeft, L.rightLane);
  and(O.leftLane, g.strictRight, R.leftLane);
  add(shift.nLeft, C.fromLeft, O.rightLane);
  add(shift.nRight, C.fromRight, O.leftLane);
  for (const [out, next] of [[O.fromLeft, shift.nLeft], [O.fromRight, shift.nRight]]) {
    gt(t.flag, next, E.M);
    m.branch(t.flag, () => m.copy(out, E.M), () => m.copy(out, next));
  }
  gt(t.a, shift.nLeft, E.threshold);
  gt(t.b, shift.nRight, E.threshold);
  or(t.a, t.a, t.b);
  and(t.a, t.a, shift.last);
  or(O.active, C.active, t.a);

  m.mark('end');
  if (extensions) {
    m.go('compactResult');
    extensions(m, { records: [L, C, R], out: O, geometry: E, consts: K,
      strictLeft: g.strictLeft, strictRight: g.strictRight, residue, divide, sub, add, gt, lt, eq, and, or, not });
  } else {
    m.seek(0);
    m.go(0);
  }
  const rows = m.lower();
  return { format: 'structural tape kernel v1', slots: m.slots, entry: m.markers.entry, rows,
    input: [L, C, R], output: O, constants: E, divisions: m.divisions,
    labels: m.markers, regions: m.ranges };
}

export function geometryRegisters(clock) {
  const { T, P, q, A, B, H0, d0, s0, J0, sc, verifyStart, M, d, w, C, v } = clock;
  const bias = 11n * P / 10n;
  const endShrink0 = s0 + J0 * q * d0;
  const endShrink1 = endShrink0 + 2n * P * q * d0;
  return {
    T, P, q, A, B, H0, d0, s0, endShrink0, endShrink1, sc, verifyStart, M,
    threshold: 4n * d, bias, addrEnd: 16n * clock.P0, ordinaryEnd: bias + P,
    wrapMiddle: bias + P / 2n, residueShift: (P - bias % P) % P,
    growStride: 3n * v, growAttackEnd: 2n * v, firstRepeat: sc / d0 + 4n * w ** 6n, C,
  };
}

export function stateRegisters(site, bias) {
  return site === null ? Object.fromEntries(inputFields.map(field => [field, 0n])) : {
    live: 1n, tau: site.tau, address: site.pi + bias, cn: BigInt(site.cn), temp: BigInt(site.temp),
    active: BigInt(site.active), leftLane: BigInt(site.leftLane), rightLane: BigInt(site.rightLane),
    fromLeft: BigInt(site.fromLeft), fromRight: BigInt(site.fromRight),
    liveOutputs: BigInt(site.outputs.filter(letter => letter !== null).length),
  };
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const program = structuralProgram(), bytes = rowBytes(program.rows);
  for (const [name, value] of [['typed-tape', ISA], ['structural-tape', program]]) {
    writeFileSync(new URL('LISTINGS/' + name + '.json', import.meta.url), JSON.stringify(value, null, 2) + '\n');
  }
  const quote = bytes.toString('hex').match(/.{1,128}/g).join('\n') + '\n';
  writeFileSync(new URL('LISTINGS/structural-quote.hex', import.meta.url), quote);
  console.log('structural slots=' + program.slots.length + ' rows=' + program.rows.length +
    ' Q=' + (program.rows.length + 2) + ' quote bytes=' + bytes.length);
}
