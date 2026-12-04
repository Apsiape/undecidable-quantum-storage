import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { compactEnvironment, compactProgram } from './compact-evaluator.mjs';
import { promote } from './evaluator-primitives.mjs';
import { makeClock, nativeFromListings, repetitionPlan } from './native-machine.mjs';
import { repetitionPatch } from './repetition-machine.mjs';
import { compactTapePatch, decodeTapeRow, ISA, quotedTape, rowBytes, tapeIntent } from './typed-tape.mjs';
import { encodeUniversalLatches, loadUniversalTable, packedUniversal, stepUniversal, unaryConfiguration }
  from './universal-machine.mjs';

const table = loadUniversalTable(), U = packedUniversal(table);
const program = JSON.parse(readFileSync(new URL('LISTINGS/compact-evaluator.json', import.meta.url)));
const bytes = quotedTape('./LISTINGS/compact-quote.hex');
assert.deepEqual(bytes, rowBytes(program.rows));
assert.deepEqual(program, compactProgram());

const h = 8192, span = 4096;
const clock = makeClock(12, { P0: span, q: 2, A: 8, B: 1, v: 16, d: 1, J0: 3, evaluatorSteps: 24000000 });
const { P0, P, T, H0, d0, s0, sc, verifyStart, M } = clock;
const lower = compactEnvironment(clock, h, program, bytes);
const higher = compactEnvironment(clock, 2 * h, program, bytes);
const { interval, quoteBase, quoteBlocks } = lower.geometry;
const { u } = interval;
const { codec, machine } = lower;
const rankCodec = higher.codec;
const literal = { mode: 'SEARCH', mu: 3n, threshold: 17n };
const ext = [0x321n, 0x108n, 0x808n];
const parentMask = (1n << BigInt(2 * h)) - 1n;
const halfMask = (1n << BigInt(h)) - 1n;
let evaluations = 0, maxTicks = 0;
const familyCounts = new Map();

function newTape(packets, lowerLiteral, external, invalid = [0, 0, 0]) {
  const incoming = packets.map(packet => packet.slice());
  const tape = Array.from({ length: span }, (_, i) => {
    const row = incoming.map(packet => packet[i]);
    const pi = interval.start + BigInt(i);
    const flags = row.reduce((sum, letter, input) => sum +
      (letter?.[0] ?? 0) * 6 ** input + invalid[input] * 6 ** 4 * 2 ** input, 0);
    return { tau: 0n, pi, 'tape.head': pi === u ? program.entry : 0,
      'tape.flags': flags, 'tape.words': [...row.map(letter => letter?.[1] ?? 0n), 0n, 0n, 0n, 0n, 0n],
      invalid: 0, external: pi === u ? external : [],
      parameter: pi === u ? encodeUniversalLatches(lowerLiteral, table) : [] };
  });
  return tape;
}

function runTape(tape, checkQuote) {
  let site = Number(u - interval.start), ticks = 0, checkedPatch = 0;
  while (tape[site]['tape.head'] !== 0 && ++ticks <= Number(clock.evaluatorSteps)) {
    const cell = tape[site];
    assert.notEqual(cell['tape.head'], 1, 'unexpected inert rejection at ' + cell.pi + ' after ' + ticks);
    const req = tapeIntent(cell, machine);
    const to = site + req.dx;
    assert.ok(to >= 0 && to < tape.length, 'escaped barrier');
    if (ticks % 16381 === 0 || req.dx === 0 && req.head === 0) {
      // Cross-check the sparse one-head update against the radius-one patch
      // at stationary, moving and retiring steps on the actual tape.
      const actual = compactTapePatch([tape[site - 1] ?? null, cell, tape[site + 1] ?? null], machine);
      assert.equal(actual['tape.head'], req.dx === 0 ? req.head : 0);
      assert.deepEqual(actual['tape.words'], req.words);
      assert.equal(actual['tape.flags'], req.flags);
      checkedPatch++;
    }
    cell['tape.words'] = req.words;
    cell['tape.flags'] = req.flags;
    cell.invalid = req.invalid;
    cell['tape.head'] = req.dx === 0 ? req.head : 0;
    if (to !== site && req.head !== 0) {
      tape[to]['tape.head'] = req.head;
      const next = tape[to]['tape.words'].slice();
      next.splice(4, 3, ...req.words.slice(4, 7));
      tape[to]['tape.words'] = next;
      site = to;
    }
  }
  assert.equal(tape[site]['tape.head'], 0, 'budget consumed with an active head');
  assert.ok(checkedPatch > 0);
  if (checkQuote) {
    for (let i = 0; i < Number(quoteBlocks); i++) {
      assert.equal(tape[Number(quoteBase - interval.start) + i]['tape.words'][7], machine.quoteBlocks[i]);
    }
  }
  maxTicks = Math.max(maxTicks, ticks);
  evaluations++;
  return ticks;
}

function resultPacket(tape) {
  if (!tape.some(cell => cell.invalid)) return Array(span).fill(null);
  return tape.map((cell, i) => {
    if (BigInt(i) < codec.start || BigInt(i) >= codec.start + BigInt(codec.bodyLength)) return [1, 0n];
    return [Math.floor(cell['tape.flags'] / 216) % 6, cell['tape.words'][3]];
  });
}

function direct(triple, lambda = literal, external = ext) {
  const promoted = promote(lambda, external, h, U);
  return nativeFromListings(triple, {
    ...clock, ...higher, mode: promoted.lambda.mode, externalWord: promoted.z,
    parameterWords: encodeUniversalLatches(promoted.lambda, table), program: repetitionPatch,
  });
}


function evaluate(name, triple, options = {}) {
  const { param = literal, extern = ext, malformed = null, flags = [0, 0, 0], checkQuote = true } = options;
  const packets = triple.map(x => codec.materialize(x, x === null));
  if (malformed) malformed(packets, codec);
  // Validation of the distributed pads is a separate pre-EVAL phase.
  const tape = newTape(packets, param, extern, flags);
  const actualTicks = runTape(tape, checkQuote);
  const expected = direct(packets.map((packet, i) => flags[i] ? null : codec.parse(packet).value), param, extern);
  assert.deepEqual(resultPacket(tape), codec.materialize(expected), name);
  const count = familyCounts.get(name) ?? 0;
  familyCounts.set(name, count + 1);
  return actualTicks;
}

const site = (pi, tau, patch = {}) => ({
  ...rankCodec.defaultState(), pi, tau, cn: 1, ...patch,
});
function trip(pi, tau, c = {}, left = {}, right = {}) {
  return [site(pi - 1n, tau, left), site(pi, tau, c), site(pi + 1n, tau, right)];
}

const plan = repetitionPlan(P0, clock.evaluatorSteps).plan;
const first = lower.geometry.values.firstRepeat;
const mainAge = (n) => (n + 1n) * d0 - 1n;
const clockAges = [
  ['purge initialization', 0n], ['purge propagation', 1n], ['purge kill', 3n],
  ['Temp reset', H0 - 1n], ['provisional', 2n * H0 - 1n], ['retire', 3n * H0 - 1n],
  ['Grow attack', d0 - 1n], ['Grow withdrawal', s0 - 1n],
  ['Shrink(0)', s0 + clock.q * d0 - 1n],
  ['Shrink(1)', lower.geometry.values.endShrink0 + clock.q * d0 - 1n],
  ['Shrink(2)', lower.geometry.values.endShrink1 + clock.q * d0 - 1n],
  ['fine verification reset', verifyStart], ['fine verification injection', verifyStart + 1n],
  ['fine verification shift', verifyStart + 2n], ['fine verification shift last', verifyStart + 1n + M],
  ['ballot', T - 1n],
];
for (const [name, age] of clockAges) {
  const c = { temp: 1, active: 1, outputs: [[1, 15n], null, [3, 43n]], fromLeft: Number(M) };
  evaluate(name, trip(100n, age, c, { rightLane: 1 }, { leftLane: 1 }));
}
evaluate('left donor priority', [site(7n, 2n * H0 - 1n), null, site(37n, 2n * H0 - 1n)]);
evaluate('right donor', [null, null, site(37n, 2n * H0 - 1n)]);
evaluate('mismatched donor clocks', [site(7n, 2n * H0 - 1n), null, site(37n, 3n * H0 - 1n)]);
evaluate('legal extended address', trip(-37n, s0 - 1n));
evaluate('halo Shrink death', [null, site(100n, s0 + clock.q * d0 - 1n), null]);
evaluate('canonical neutral vs empty', [null, null, null]);

const bodyAt = Number(codec.start);
evaluate('wrong slot tag', trip(100n, 0n), { malformed(packets) { packets[1][bodyAt + 1] = [4, 0n]; } });
evaluate('out of range age', trip(100n, 0n), {
  malformed(packets) {
    const end = bodyAt + 1 + Number(lower.geometry.values.clockBits);
    for (let i = bodyAt + 1; i < end; i++) packets[1][i] = [2, 1n];
  },
});
for (const [name, digit] of [['obsolete scalar tag', [3, 0n]], ['extra scalar word bit', [2, 3n]]]) {
  evaluate(name, trip(100n, 0n), { malformed(packets) { packets[1][bodyAt + 1] = digit; } });
}
evaluate('upstream invalid pad', trip(100n, 0n), {
  flags: [0, 1, 0], malformed(packets) { packets[1][0] = [1, 1n]; },
});
evaluate('lock SEARCH', trip(100n, 0n), { param: { ...literal, threshold: 0n }, extern: [0n, 7n, 0n] });
evaluate('halted parent before decode', trip(100n, 0n), {
  param: { mode: 'halted' }, checkQuote: false,
  malformed(packets) { packets[1][bodyAt] = null; },
});

let start = 0n;
const entry = [];
for (const step of plan) {
  entry.push({ step, start });
  start += step.count;
}
const mailPatch = {
  X: [2, 0x781n], Y: [5, 0x505n], inputs: [[2, 1n], [2, 1n], [3, 0n]],
  outputs: [[5, 41n], [2, 77n], [3, 17n]], mail: [[4, 19n], [2, 25n]],
  validationLetter: [[1, 0n], [2, 67n]], validationBit: [1, 0], invalid: 1,
  external: [halfMask, 7n, 3n], parameter: Array(9).fill(16n), 'tape.flags': 3 * 216,
  'tape.words': Array.from({ length: 8 }, (_, i) => BigInt(i) + (1n << BigInt(h + 50))),
};
const evalPhase = entry.find(row => row.step.op === 'eval');
for (const { step, start: initial } of entry) {
  if (step.op === 'eval') continue;
  const pos = step.op === 'vote_validate' || step.op === 'form_result' ? interval.start + codec.start
    : step.route ? BigInt(step.op === 'inject' ? step.route.source : step.route.dest) * P0 + 11n
    : u;
  const age = mainAge(first + initial);
  evaluate(step.op + (step.direction ? ' ' + step.direction : ''), trip(pos, age, mailPatch,
    { ...mailPatch, mail: [[5, 31n], [4, 32n]] },
    { ...mailPatch, mail: [[4, 21n], [3, 22n]] }));
}
const validationAge=mainAge(first+entry.find(row=>row.step.op==='vote_validate').start);
const digitAddress=interval.start+codec.start;
for (const [label, letter] of [
  ['fixed scalar zero',[2,0n]], ['fixed scalar one',[2,1n]],
  ['obsolete scalar tag',[3,0n]], ['second low bit',[2,2n]],
  ['nonzero high half',[2,1n<<BigInt(h)]]]) {
  evaluate('represented scalar validation '+label,
    trip(digitAddress, validationAge,{inputs:[letter,letter,null]}));
}
evaluate('second LOAD transfer', trip(u, mainAge(first +
  entry.find(row => row.step.op === 'load_shift').start + 1n), mailPatch,
  mailPatch, { ...mailPatch, external: [19n, 777n, 13n] }));
evaluate('SEARCH mask carry in represented LOAD', trip(u, mainAge(first +
  entry.find(row => row.step.op === 'load').start)), { param: { ...literal, mu: halfMask } });

const ua = unaryConfiguration(0, table);
let previous;
while (ua.state !== table.halt) {
  previous = { ...ua, tape: ua.tape.slice() };
  stepUniversal(ua, table);
}
const oldPlanes = Object.fromEntries(U.symbols.map(symbol => [symbol, previous.tape.reduce(
  (bits, old, i) => old === symbol ? bits | 1n << BigInt(i) : bits, 0n,
)]));
evaluate('LOCKED U step halts before parsing', trip(100n, 0n), {
  param: { mode: 'LOCKED', state: previous.state, head: 1n << BigInt(previous.head), planes: oldPlanes },
  checkQuote: false,
});
evaluate('LOCKED U step uses true LOAD operand', trip(u, mainAge(first +
  entry.find(row => row.step.op === 'load').start), mailPatch), {
  param: { mode: 'LOCKED', state: 'INIT', head: 1n, planes: { '1': 1n } },
});
evaluate('LOCKED U head crosses half-word seam', trip(u, mainAge(first +
  entry.find(row => row.step.op === 'load').start), mailPatch), {
  param: { mode: 'LOCKED', state: 'INIT', head: 1n << BigInt(h - 1), planes: {} },
});

const evalAge = mainAge(first + evalPhase.start);
const find = predicate => {
  const k = program.rows.findIndex(predicate);
  assert.ok(k >= 0);
  return k + 2;
};
const withHead = (head, scratch = {}) => ({
  ...mailPatch, 'tape.head': head, ...scratch,
});
for (const op of ISA.opcodes) {
  const at = program.rows.findIndex(row => row.op === op);
  assert.ok(at >= 0, op);
  evaluate('represented EVAL ' + op, trip(u, evalAge, withHead(at + 2)));
}
for (const alu of ISA.alu) {
  const pc = find(row => row.op === 'WORD' && row.alu === alu);
  const values = [parentMask, halfMask, 5n, 0n, (halfMask + 1n) << 1n, 1n, halfMask, parentMask];
  evaluate('represented ALU ' + alu, trip(u, evalAge, withHead(pc, { 'tape.words': values })));
}
const seek = find(row => row.op === 'SEEK_WORD'), stand = find(row => row.op === 'PASS');
const moving = (target, values) => withHead(seek, { 'tape.words':
  Array.from({ length: 8 }, (_, i) => i === program.rows[seek - 2].a ? target : values + BigInt(i)) });
evaluate('two moving arrivals, left wins', trip(u, evalAge, withHead(0), moving(u, 800n), moving(u, 900n)));
evaluate('stationary arrival wins', trip(u, evalAge, withHead(stand), moving(u, 800n), moving(u, 900n)));
evaluate('right wins if left clocks differ', [site(u - 1n, evalAge - 1n, moving(u, 800n)),
  site(u, evalAge, withHead(0)), site(u + 1n, evalAge, moving(u, 900n))]);
evaluate('outgoing plus incoming old-cell writes', trip(u, evalAge, moving(u + 3n, 1000n),
  moving(u, 800n), moving(u, 900n)));
evaluate('barrier drops request', trip(interval.end - 1n, evalAge, moving(interval.end, 1000n),
  withHead(0), moving(interval.end - 1n, 900n)));
evaluate('inert reject stationary priority', trip(u, evalAge, withHead(1), moving(u, 800n), moving(u, 900n)));
evaluate('malformed TAG_OUT operand', trip(u, evalAge, withHead(find(row => row.op === 'TAG_OUT'),
  { 'tape.words': Array(8).fill(parentMask) }), moving(u, 800n), moving(u, 900n)));
evaluate('last legal PC', trip(u, evalAge, withHead(machine.Q - 1), moving(u, 800n), moving(u, 900n)));

const lastRoute = entry.find(row => row.step.op === 'overwrite' && row.step.direction === 'output');
const repStride = clock.C + P;
evaluate('repetition 1 clears its own private bank', trip(u, mainAge(first + repStride), mailPatch));
evaluate('repetition 2 writes its own private bank', trip(BigInt(lastRoute.step.route.dest) * P0,
  mainAge(first + 2n * repStride + lastRoute.start), mailPatch));
evaluate('padding after the last output', trip(u, mainAge(first + clock.total), mailPatch));
console.log('compact EVAL compared to direct native rule: ' + evaluations + ' triples, ' +
  familyCounts.size + ' named cases, max ' + maxTicks + ' ticks');
console.log(JSON.stringify(Object.fromEntries(familyCounts)));


const quotePC = find(row => row.op === 'QUOTE');
const quoteOperand = program.rows[quotePC - 2].a;
const zeroQuote = mailPatch['tape.words'].slice();
zeroQuote[quoteOperand] = 0n;
evaluate('represented QUOTE returns a nonzero original block', trip(u, evalAge,
  withHead(quotePC, { 'tape.words': zeroQuote })));

function wholeRepetition(triple) {
  const size = Number(P), middle = size, end = 3 * size;
  const shells = triple.map(state => codec.materialize(state, state === null));
  let tape = Array.from({ length: end }, (_, i) => ({
    ...codec.defaultState(), pi: BigInt(i % size), X: shells[Math.floor(i / size)][i % span],
    'tape.words': Array(8).fill(0n), cn: 1,
  }));
  const env = {
    ...clock, ...lower, parameterWords: encodeUniversalLatches(literal, table),
  };
  function alignedShift(step) {
    // The clipped row has positive grade on every internal edge including
    // home wraps. Composing old-row unit shifts thus pulls a single value
    // at exactly the accumulated displacement. Missing input is explicit.
    const direction = Math.sign(step.route.k), lane = direction < 0 ? 0 : 1;
    const dx = direction * Number(step.count);
    tape = tape.map((cell, i) => {
      const source = tape[i - dx];
      if (step.direction === 'gather') {
        return { ...cell, validationLetter: [cell.validationLetter[0], source?.validationLetter[1] ?? null],
          validationBit: [cell.validationBit[0], source?.validationBit[1] ?? 1] };
      }
      const mail = cell.mail.slice();
      mail[lane] = source?.mail[lane] ?? null;
      return { ...cell, mail };
    });
  }
  function spreadAligned(op) {
    const liveFlags = Array.from({ length: tape.length / span }, () => 0);
    for (const [i, cell] of tape.entries()) {
      const flag = op === 'result_flag' ? cell.invalid : cell.validationBit[0];
      if (flag) liveFlags[Math.floor(i / span)] = 1;
    }
    tape = tape.map((cell, i) => {
      const fifth = Math.floor(i / span) % 5, flag = liveFlags[Math.floor(i / span)];
      if (op === 'result_flag') return fifth === 2 ? { ...cell, invalid: flag } : cell;
      if (fifth < 1 || fifth > 3) return cell;
      return { ...cell, validationBit: [flag, cell.validationBit[1]] };
    });
  }
  let evalTicks = 0;
  const collapsed = new Set(['shift', 'validate_or', 'result_flag', 'eval']);
  for (const { step, start } of entry) {
    const age = mainAge(first + start);
    // Exact clock projection on the aligned occupied row. Intervening
    // Purges retain the row and cannot change any transaction field.
    tape.forEach(cell => { cell.tau = age; });
    if (step.op === 'shift') { alignedShift(step); continue; }
    if (step.op === 'validate_or' || step.op === 'result_flag') { spreadAligned(step.op); continue; }
    if (step.op === 'eval') {
      const central = tape.slice(middle + 2 * span, middle + 3 * span);
      const position = Number(u - interval.start);
      const first = repetitionPatch(central.slice(position - 1, position + 2),
        { program: { ...step, offset: 0n }, repetition: 0 }, env);
      assert.deepEqual(first, compactTapePatch(central.slice(position - 1, position + 2), machine));
      evalTicks = runTape(central, true);
      // After gathering, no operation in the target home reads another
      // home's output. Execute its exact EVAL and retain the other homes
      // only as unaffected suppliers for the projected calculation.
      tape.splice(middle + 2 * span, span, ...central);
      continue;
    }
    assert.ok(!collapsed.has(step.op));
    for (let offset = 0n; offset < step.count; offset++) {
      const local = { program: { ...step, offset }, repetition: 0 };
      tape = tape.map((cell, i) => ({
        ...cell,
        ...repetitionPatch([tape[i - 1] ?? null, cell, tape[i + 1] ?? null], local,
          { ...env, externalWord: ext[Math.min(2, Math.max(0, Number(cell.pi - u)))] }),
      }));
    }
  }
  const target = direct(triple);
  const expected = codec.materialize(target);
  for (let fifth = 0; fifth < 5; fifth++) {
    const actual = tape.slice(middle + fifth * span, middle + (fifth + 1) * span)
      .map(cell => cell.outputs[0]);
    assert.deepEqual(actual, expected, 'output fifth ' + fifth);
  }
  assert.equal(start, clock.total);
  assert.ok(evalTicks < Number(clock.evaluatorSteps));
  console.log('complete toy repetition: ' + clock.total + ' Main cycles before padding, ' +
    evalTicks + ' actual EVAL transitions, all five output fifths equal the direct ' + (target ? 'live' : 'dead') + ' result');
}
wholeRepetition(trip(u, evalAge, moving(u + 3n, 1000n), moving(u, 800n), moving(u, 900n)));
wholeRepetition([site(10n, 0n), site(100n, s0 + clock.q * d0 - 1n), site(111n, 0n)]);
