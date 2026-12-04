// The 42 geometry literals of the listed evaluator, recomputed from the paper's formulas
// (GEOMETRY-LITERALS.md gives each formula, its location in the paper and the sentence of
// the proof that uses it). The certificate calls checkGeometryLiterals: it compares these
// values with what the supplement's generator emits, compactEnvironment(...).geometry.values,
// and with the literal table that the tape machine actually returns for GEOMETRY rows,
// machine.literals, name by name, at toy clocks and at clocks of the paper's own form.
// The formulas below are written from the paper; they do not call the generator.
import assert from 'node:assert/strict';

export const bitlength = x => { assert.ok(x >= 0n); return x === 0n ? 0n : BigInt(x.toString(2).length); };
const ceilDiv = (a, b) => (a + b - 1n) / b;
const max = (a, b) => (a > b ? a : b);

// Section 3.1 (construction.tex:44-45), Section 3.2 (construction.tex:76) and the
// EVAL reservation w^64 of Section 3.7 (construction.tex:126, 143, 161).
export function paperBase(w) {
  w = BigInt(w);
  return { w, P0: 1n << w, q: w * w, A: w ** 3n, B: 128n * w * w, v: w ** 4n, d: 4n * w + 8n,
    J0: 3n ** w / (w * w), E: w ** 64n };
}

// Constants of the listed completion that the formulas use. Each is asserted against
// the listing by the caller: rows = 44,390 (paper, Section 3.7); registers = 645 slots;
// F = 6^4 * 2^3 flag values (Section 3.3, typed-tape.json); the field counts of the
// packet layout (Section 3.3 allocation list, serializer.json): 12 letters, 20 words,
// 8 one-bit scalars; 64 rows per quotation block and 16 octets per row (typed-tape.json).
export const LISTED = { rows: 44390n, registers: 645n, F: 10368n, letters: 12n, words: 20n, bits: 8n,
  blockRows: 64n, rowBytes: 16n };

export function literalFormulas(base, { U_initial, U_halt }, listed = LISTED) {
  const { w, P0, q, A, B, v, d, J0, E } = base;
  const P = 5n * P0, M = 128n * d, H0 = 2n * q + 2n, d0 = (2n * A + 4n) * H0;
  const G = (7n * P) / (5n * v), C = 64n * P0 + E;
  // Clock (construction.tex:74-78, 161; TUPLE.md principal dates).
  const s0 = 3n * v * G * d0;
  const endShrink0 = s0 + q * J0 * d0;          // s_1
  const endShrink1 = endShrink0 + 2n * P * q * d0;
  const sc = endShrink1 + 2n * P * q * d0;      // s_c = s_1 + 4Pq d_0
  const firstRepeat = sc / d0 + 4n * w ** 6n;   // Main-cycle index
  const verifyStart = (firstRepeat + 3n * C + 2n * P) * d0;
  const T = verifyStart + (4n * w ** 6n + 10n) * d0;
  assert.equal(T, d0 * (3n * v * G + q * J0 + 4n * P * q + 3n * C + 2n * P + 8n * w ** 6n + 10n),
    'the clock is the displayed T of Section 3.7');
  // Packet layout (construction.tex:84; serializer.json).
  const Q = listed.rows + 2n, F = listed.F;
  const clockBits = bitlength(T - 1n), addressBits = bitlength(16n * P0 - 1n);
  const headBits = bitlength(Q - 1n), flagsBits = bitlength(F - 1n), counterBits = bitlength(M);
  const J = 1n + clockBits + addressBits + 5n * listed.letters + 2n * listed.words + listed.bits +
    headBits + flagsBits + 2n * counterBits;
  const u = P / 2n;
  return {
    T, P, q, A, B, H0, d0, s0, endShrink0, endShrink1, sc, verifyStart, M,
    threshold: 4n * d,
    bias: (11n * P0) / 2n,                      // 11P/10, the code of address 0
    addrEnd: 16n * P0,                          // 21P/10 + 11P/10, number of address codes
    ordinaryEnd: (11n * P0) / 2n + P,           // code of address P
    wrapMiddle: (11n * P0) / 2n + P / 2n,       // code of address P/2
    residueShift: (9n * P) / 10n,               // (-11P/10) mod P
    growStride: 3n * v, growAttackEnd: 2n * v,
    firstRepeat, C, P0, u,
    start: 2n * P0 + (P0 - J) / 2n,             // central fifth starts at 2P0; lower centring
    bodyLength: J, addressBits, clockBits, headBits, flagsBits, counterBits, Q, F,
    total: 37n + 36n * P0 + E,                  // one repetition outside EVAL, plus EVAL
    quoteBytes: listed.rowBytes * listed.rows,
    U_initial, U_halt, w,
    quoteBase: u + max(listed.registers, ceilDiv(J, 2n) + 1n),
    quoteBlocks: ceilDiv(listed.rows, listed.blockRows),
    evaluatorSteps: E,
  };
}

// The structural subset that geometryRegisters (structural-tape.mjs) returns.
export const STRUCTURAL = ['T', 'P', 'q', 'A', 'B', 'H0', 'd0', 's0', 'endShrink0', 'endShrink1', 'sc',
  'verifyStart', 'M', 'threshold', 'bias', 'addrEnd', 'ordinaryEnd', 'wrapMiddle', 'residueShift',
  'growStride', 'growAttackEnd', 'firstRepeat', 'C'];

// Clocks at which the generator's literals are compared with the formulas.
// Full: the generator's whole literal table, through compactEnvironment, at a toy clock used by
// every whole-evaluator test and at three clocks of the paper's own form (P0 = 2^w, q = w^2, ...).
// w = 1000 and w = 2000 make the packet term of quoteBase the larger one.
// Structural: geometryRegisters at the two smaller toy clocks of the structural tests, and the
// three clocks that the certificate's own semantic kernel test (kernel-check.mjs) supplies.
export const FULL = [
  ['toy w=12 (whole-evaluator tests)', 12, { P0: 4096, q: 2, A: 8, B: 1, v: 16, d: 1, J0: 3, evaluatorSteps: 24000000 }],
  ['paper form w=128', 128, null], ['paper form w=1000', 1000, null], ['paper form w=2000', 2000, null],
];
export const STRUCTURAL_ONLY = [
  ['toy w=9 (test-structural-tape)', 9, { P0: 512, q: 2, A: 8, B: 1, v: 16, d: 1, J0: 3, evaluatorSteps: 5 }],
  ['toy w=8 (test-machines)', 8, { P0: 256, q: 2, A: 8, B: 1, v: 16, d: 1, J0: 3, evaluatorSteps: 5 }],
];
const toyBase = (w, t) => ({ w: BigInt(w), P0: BigInt(t.P0), q: BigInt(t.q), A: BigInt(t.A), B: BigInt(t.B),
  v: BigInt(t.v), d: BigInt(t.d), J0: BigInt(t.J0), E: BigInt(t.evaluatorSteps) });

// The binding of the geometry registers, checked over EVERY path of the executing program.
// Registers are words of the stationary track (operand slot 7) at cells u + slot index. A row
// writes that track iff dest = 7 and its opcode is SET, WORD, LATCH, GEOMETRY, QUOTE, TAG or
// U_TABLE, at the cell under the head before the row's move. The head offset from u is tracked
// by abstract interpretation over the control-flow graph (head codes; entry 2 at offset 0, where
// INIT installs the head): SEEK imm leaves the head at u + imm; SEEK_WORD leaves it at an unknown
// cell; every other row adds its move (-1, 0, +1); TEST has both continuations; a join holding
// more than 64 offsets becomes unknown. The certificate asserts:
//  (a) the rows that can write a geometry register at a known offset are exactly the 42 GEOMETRY
//      rows of the preamble (3331-3414), the row loading literal i sitting on register i;
//  (b) the only stationary-track writer at an unknown offset is the QUOTE row 3829 of the quote
//      copy, whose twelve rows 3820-3831 and their only entries are as below, so that on its i-th
//      visit (i < quoteBlocks) the head is at quoteBase + i, and quoteBase >= u + 645 lies beyond
//      every register (the literal formula, compared with the generator above);
//  (c) every read of a geometry register, and every stationary-track read at an unknown offset,
//      comes after the preamble load of that register (all 42 for unknown offsets) on every path.
// So every read returns literal i, at every rank (the represented GEOMETRY opcode copies the
// register).
const STATIONARY_WRITERS = new Set(['SET', 'WORD', 'LATCH', 'GEOMETRY', 'QUOTE', 'TAG', 'U_TABLE']);
const BINARY_ALU = new Set(['AND', 'OR', 'XOR', 'ADD', 'EQ', 'LT']);
export function checkGeometryBinding(rows, slots, isa) {
  const register = name => slots.includes('geometry.' + name) ? 'geometry.' + name : 'compact.geometry.' + name;
  const slotOf = name => slots.indexOf(register(name));
  const literalAt = new Map(isa.geometryNames.map((name, i) => [slotOf(name), i]));
  assert.equal(literalAt.size, 42);
  assert.ok(Math.max(...literalAt.keys()) < Number(LISTED.registers), 'geometry registers inside [u, u+645)');
  const R = rows.length, row = pc => rows[pc - 2];
  const moves = [0, -1, 1], TOP = null, WIDEN = 64;
  const succ = (pc, pos) => {
    const r = row(pc);
    if (r.op === 'SEEK') return [[r.next, [r.immediate]]];
    if (r.op === 'SEEK_WORD') return [[r.next, TOP]];
    const after = pos === TOP ? TOP : pos.map(p => p + moves[r.move]);
    return r.op === 'TEST' ? [[r.next, after], [r.zero, after]] : [[r.next, after]];
  };
  const at = new Map([[2, [0]]]), preds = new Map(), work = [2];
  while (work.length) {
    const pc = work.pop();
    for (const [n, pos] of succ(pc, at.get(pc))) {
      if (n === 0 || n === 1) continue;
      assert.ok(n >= 2 && n <= R + 1, 'continuation inside the program at pc ' + pc);
      if (!preds.has(n)) preds.set(n, new Set());
      preds.get(n).add(pc);
      const old = at.get(n);
      let joined;
      if (old === undefined) joined = pos;
      else if (old === TOP || pos === TOP) joined = TOP;
      else { const s = [...new Set([...old, ...pos])].sort((x, y) => x - y); joined = s.length > WIDEN ? TOP : s; }
      if (old === undefined || (old !== TOP && (joined === TOP || joined.length !== old.length))) { at.set(n, joined); work.push(n); }
    }
  }
  // (a) and (b): the writers.
  const known = [], unknown = [];
  let writers = 0;
  for (const [pc, pos] of at) {
    const r = row(pc);
    if (r.dest !== 7 || !STATIONARY_WRITERS.has(r.op)) continue;
    writers++;
    if (pos === TOP) { unknown.push(pc); continue; }
    const hit = pos.filter(p => literalAt.has(p));
    if (hit.length) known.push({ pc, r, pos, hit });
  }
  assert.equal(known.length, 42, 'rows that can write a geometry register at a known offset');
  for (const { pc, r, pos, hit } of known) {
    assert.ok(pc >= 3331 && pc <= 3414, 'geometry register written outside the preamble at pc ' + pc);
    assert.equal(r.op, 'GEOMETRY', 'geometry register written by a non-GEOMETRY row at pc ' + pc);
    assert.equal(pos.length, 1, 'preamble load at one offset, pc ' + pc);
    assert.equal(r.immediate, literalAt.get(hit[0]), 'GEOMETRY row ' + pc + ' loads its own register');
  }
  assert.equal(new Set(known.map(k => k.hit[0])).size, 42, 'each geometry register loaded');
  assert.deepEqual(unknown, [3829], 'stationary-track writers at an unknown offset');
  const [A, B, Rg, W] = [4, 5, 6, 7];
  const quoteCopy = {
    3820: { op: 'SEEK', immediate: slotOf('quoteBlocks'), next: 3821 },
    3821: { op: 'WORD', dest: B, a: W, alu: 'COPY', next: 3822 },
    3822: { op: 'SEEK', immediate: slotOf('quoteBase'), next: 3823 },
    3823: { op: 'WORD', dest: A, a: W, alu: 'COPY', next: 3824 },
    3824: { op: 'SEEK_WORD', a: A, next: 3825 },
    3825: { op: 'SET', dest: A, immediate: 0, next: 3826 },
    3826: { op: 'WORD', dest: Rg, a: A, b: B, alu: 'LT', next: 3827 },
    3827: { op: 'TEST', a: Rg, next: 3828, zero: 3832 },
    3828: { op: 'FLAGS', immediate: 0, next: 3829 },
    3829: { op: 'QUOTE', dest: W, a: A, next: 3830 },
    3830: { op: 'SET', dest: Rg, immediate: 1, next: 3831 },
    3831: { op: 'WORD', move: 2, dest: A, a: A, b: Rg, alu: 'ADD', next: 3826 },
  };
  for (const [pc, want] of Object.entries(quoteCopy)) {
    const r = row(Number(pc));
    for (const k of ['op', 'move', 'dest', 'a', 'b', 'alu', 'immediate', 'next', 'zero'])
      assert.equal(r[k], want[k] ?? (k === 'alu' ? 'COPY' : 0), 'quote-copy row ' + pc + ' field ' + k);
  }
  for (let pc = 3821; pc <= 3831; pc++)
    assert.deepEqual([...(preds.get(pc) ?? [])].sort((x, y) => x - y), pc === 3826 ? [3825, 3831] : [pc - 1],
      'only entries of quote-copy row ' + pc);
  // (c): reads after loads, by a must-analysis (intersection at joins).
  const reads7 = r => r.op === 'WORD' ? r.a === 7 || (BINARY_ALU.has(r.alu) && r.b === 7)
    : ['TEST', 'PUBLISH', 'QUOTE', 'TAG_OUT', 'U_TABLE', 'SEEK_WORD'].includes(r.op) && r.a === 7;
  const loaded = new Map([[2, new Set()]]), queue = [2];
  while (queue.length) {
    const pc = queue.pop(), r = row(pc), pos = at.get(pc);
    let must = loaded.get(pc);
    if (r.dest === 7 && STATIONARY_WRITERS.has(r.op) && pos !== TOP && pos.length === 1 && literalAt.has(pos[0]))
      must = new Set([...must, pos[0]]);
    for (const [n] of succ(pc, pos)) {
      if (n === 0 || n === 1) continue;
      const old = loaded.get(n);
      if (old === undefined) { loaded.set(n, must); queue.push(n); continue; }
      const meet = new Set([...old].filter(x => must.has(x)));
      if (meet.size !== old.size) { loaded.set(n, meet); queue.push(n); }
    }
  }
  let geometryReads = 0;
  const unknownReads = [];
  for (const [pc, pos] of at) {
    const r = row(pc);
    if (!reads7(r)) continue;
    if (pos === TOP) {
      unknownReads.push(pc);
      assert.equal(loaded.get(pc).size, 42, 'stationary read at an unknown offset before the whole preamble, pc ' + pc);
      continue;
    }
    for (const p of pos) if (literalAt.has(p)) {
      geometryReads++;
      assert.ok(loaded.get(pc).has(p), 'geometry register ' + isa.geometryNames[literalAt.get(p)] + ' read before its load at pc ' + pc);
    }
  }
  return { reachable: at.size, writers, geometryReads, unknownReads };
}

export async function checkGeometryLiterals({ moduleOf, program, U, isa, kernelGeometry, rows, log = console.log }) {
  if (rows) {
    const b = checkGeometryBinding(rows, program.slots, isa);
    log('Geometry registers, over every path of the executing program (' + b.reachable + ' reachable rows): of ' + b.writers +
      ' stationary-track writers, only the 42 GEOMETRY rows of the preamble (3331-3414) can write a geometry register,' +
      ' register i receiving literal i; the one writer at an unknown offset is the quote copy (3829, cells quoteBase+i);' +
      ' all ' + b.geometryReads + ' geometry-register reads, and the ' + b.unknownReads.length + ' stationary reads at unknown offsets (' +
      b.unknownReads.sort((x, y) => x - y).join(', ') + '), follow the preamble loads on every path.');
  }
  // Bind the listed constants of the formulas to the listing itself.
  assert.equal(BigInt(program.rows.length), LISTED.rows);
  assert.equal(BigInt(new Set(program.slots).size), LISTED.registers);
  assert.equal(BigInt(isa.flagsDomain), LISTED.F);
  assert.equal(LISTED.F, 6n ** 4n * 2n ** 3n);
  assert.equal(BigInt(isa.rowsPerQuoteBlock), LISTED.blockRows);
  assert.equal(BigInt(isa.bytesPerRow), LISTED.rowBytes);
  assert.equal(isa.geometryNames.length, 42);
  const fixed = { U_initial: BigInt(U.states.indexOf(U.initial)), U_halt: BigInt(U.states.indexOf(U.halt)) };
  assert.ok(fixed.U_initial >= 0n && fixed.U_halt >= 0n && fixed.U_initial !== fixed.U_halt);

  const { makeClock } = await moduleOf('native-machine');
  const { compactEnvironment } = await moduleOf('compact-evaluator');
  const { geometryRegisters } = await moduleOf('structural-tape');
  let compared = 0;
  function compare(label, names, want, got, what) {
    for (const name of names) {
      assert.ok(Object.hasOwn(want, name), 'no formula for ' + name);
      assert.equal(got[name], want[name],
        'geometry literal ' + name + ' at ' + label + ' (' + what + '): formula ' + want[name] + ', emitted ' + got[name]);
      compared++;
    }
  }
  for (const [label, w, toy] of FULL) {
    const base = toy ? toyBase(w, toy) : paperBase(w);
    const want = literalFormulas(base, fixed);
    const clock = makeClock(w, toy ?? {});
    const env = compactEnvironment(clock, toy ? 8192 : 16384, program);
    compare(label, isa.geometryNames, want, env.geometry.values, 'compactGeometry');
    const table = Object.fromEntries(isa.geometryNames.map((name, i) => [name, env.machine.literals[i]]));
    assert.equal(env.machine.literals.length, 42);
    compare(label, isa.geometryNames, want, table, 'GEOMETRY row table of the tape machine');
    log('Geometry literals at ' + label + ': all 42 equal their formulas, in the generator and in the tape machine.');
  }
  for (const [label, w, toy] of STRUCTURAL_ONLY) {
    const want = literalFormulas(toyBase(w, toy), fixed);
    compare(label, STRUCTURAL, want, geometryRegisters(makeClock(w, toy)), 'geometryRegisters');
  }
  if (kernelGeometry) for (const [label, args] of kernelGeometry.clocks) {
    const [w, P0, q, A, B, v, d, J0, E] = args;
    const want = literalFormulas({ w, P0, q, A, B, v, d, J0, E }, fixed);
    compare(label, STRUCTURAL, want, kernelGeometry.geometry(...args), 'kernel-check geometry()');
  }
  log('Geometry literal assertion: ' + compared + ' name-by-name comparisons with the formulas of GEOMETRY-LITERALS.md, 0 differences.');
  return compared;
}
