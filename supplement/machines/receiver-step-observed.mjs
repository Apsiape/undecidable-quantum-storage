import { readFileSync, writeFileSync } from 'node:fs';

export const listing = JSON.parse(
  readFileSync(new URL('./LISTINGS/receiver.json', import.meta.url), 'utf8'),
);
const radix = listing.tracks.radix;
const trackNames = listing.tracks.digits;

// Each emitted row is one finite head state. The row forms below act on one
// old cell, its end tests, and at most two of its radix-16 tracks.
export function compileReader(width, n0, source = listing) {
  if (BigInt(n0) < 1n || BigInt(width) < 1n) throw new RangeError('positive width and n0 required');
  const rows = {};
  const returns = new Map();
  let last = 0;
  const operands = [];
  const label = stem => '@' + stem + '_' + (++last);
  const put = (id, row) => {
    if (Object.hasOwn(rows, id)) throw new Error('duplicate state ' + id);
    rows[id] = row;
    return id;
  };
  const headHome = target => {
    if (!returns.has(target)) {
      returns.set(target, put(label('home'), { op: 'home', target }));
    }
    return returns.get(target);
  };
  const add = (op, fields = {}) => put(label(op), { op, ...fields });
  const abort = 'reject';

  function expandBlock(block) {
    for (const raw of block) {
      const tokens = raw.slice();
      let name = null;
      if (tokens[0].endsWith(':')) name = tokens.shift().slice(0, -1);
      if (!tokens.length) throw new Error('empty assembly instruction');
      if (name) operands.push([name, 'jump', '__fallthrough']);
      const [op, a, b] = tokens;
      if (op === 'multiply') {
        const loop = label('mulLoop'), odd = label('mulOdd'), shift = label('mulShift');
        const end = label('mulEnd');
        expandBlock([
          ['copy', a, 'mulA'], ['copy', b, 'mulB'], ['clear', 'product'],
          [loop + ':', 'ifzero', 'mulB', end], ['ifodd', 'mulB', odd],
          ['jump', shift], [odd + ':', 'add', 'product', 'mulA'],
          [shift + ':', 'shr', 'mulB'], ['ifzero', 'mulB', end],
          ['shl', 'mulA'], ['jump', loop], [end + ':', 'copy', 'product', a],
        ]);
      } else if (op === 'bitlen') {
        const loop = label('lenLoop'), end = label('lenEnd');
        expandBlock([
          ['copy', a, 'tmp'], ['clear', b],
          [loop + ':', 'ifzero', 'tmp', end], ['shr', 'tmp'], ['inc', b],
          ['jump', loop], [end + ':', 'jump', '__fallthrough'],
        ]);
      } else {
        operands.push([label(op), ...tokens]);
      }
    }
  }

  function lowerSweep(id, action, dest, src, next) {
    const memories = action === 'inc' || action === 'dec' || action === 'add' ||
      action === 'shl' || action === 'shr' ? [0, 1] : [0];
    const ids = memories.map(() => label('sweep'));
    for (const m of memories) {
      put(ids[m], { op: 'sweep', action, dest, src, m, ids, next: headHome(next), abort });
    }
    if (action === 'shr') {
      const start = add('seekRight', { next: ids[0] });
      put(id, { op: 'jump', next: start });
    } else {
      put(id, { op: 'jump', next: ids[action === 'inc' || action === 'dec' ? 1 : 0] });
    }
  }

  function lowerCompare(id, a, b, relation, yes, no, immediate = null) {
    const ids = [-1, 0, 1].map(() => label('cmp'));
    const targets = [-1, 0, 1].map(value => headHome(relation.includes(value) ? yes : no));
    for (const m of [-1, 0, 1]) {
      put(ids[m + 1], { op: 'compare', a, b, m, ids, targets });
    }
    if (immediate === null) {
      put(id, { op: 'jump', next: ids[1] });
    } else {
      put(id, { op: 'compare', a, b, m: 0, ids, targets, immediate });
    }
  }

  function lowerCursor(id, action, choices) {
    const targets = choices.map(headHome);
    if (action === 'next') {
      targets.push(add('mark', { next: headHome(choices[0]) }));
    }
    put(id, { op: 'cursor', action, targets });
  }

  expandBlock(source.program);
  for (const [i, [id, op, ...args]] of operands.entries()) {
    const next = operands[i + 1]?.[0];
    const [a, b, c] = args;
    switch (op) {
      case 'jump': put(id, { op, next: a === '__fallthrough' ? next : a }); break;
      case 'inc': case 'dec': case 'shl': case 'shr': case 'clear':
        lowerSweep(id, op, a, null, next); break;
      case 'copy': lowerSweep(id, op, b, a, next); break;
      case 'add': lowerSweep(id, op, a, b, next); break;
      case 'ifzero': lowerCompare(id, a, null, [0], b, next); break;
      case 'ifgt': lowerCompare(id, a, b, [1], c, next); break;
      case 'ifle': lowerCompare(id, a, b, [-1, 0], c, next); break;
      case 'ifne': lowerCompare(id, a, b, [-1, 1], c, next); break;
      case 'ifltimm': lowerCompare(id, a, null, [-1], c, next, b); break;
      case 'ifodd': put(id, { op, a, yes: b, no: next }); break;
      case 'imm': {
        const symbols = [...BigInt(b === 'w' ? width : b).toString(16)]
          .reverse().map(x => Number.parseInt(x, 16));
        const ids = [id, ...symbols.slice(1).map(() => label('constant'))];
        const tail = add('zeroTail', { a, next: headHome(next) });
        symbols.forEach((digit, j) => {
          put(ids[j], { op: 'constant', a, digit, last: j === symbols.length - 1,
            more: ids[j + 1] ?? tail, next: headHome(next), overflow: headHome(c ?? abort) });
        });
        break;
      }
      case 'mark': put(id, { op, next: a }); break;
      case 'next': lowerCursor(id, op, [a, b]); break;
      case 'read_literal': lowerCursor(id, op, [a, b, c]); break;
      case 'read_ref': lowerCursor(id, op, [a, b]); break;
      case 'publish': lowerCursor(id, 'publish' + a, [b]); break;
      case 'flip': put(id, { op, a, next }); break;
      case 'ready': put(id, { op, next }); break;
      case 'stop': case 'abort': put(id, { op }); break;
      default: throw new Error('unknown assembly opcode ' + op);
    }
  }

  const bits = BigInt(n0).toString(2);
  const beforeLaunch = Object.keys(rows).length;
  for (const [i, b] of [...bits].entries()) {
    put('c' + (i + 1), { op: 'launch', bit: Number(b),
      next: i + 1 === bits.length ? 'c_ret' : 'c' + (i + 2) });
  }
  put('c_ret', { op: 'home', target: operands[0][0] });
  return { format: 'receiver factored rows v1', rows, start: 'c1',
    routineStates: beforeLaunch, launchStates: bits.length + 1,
    tracks: source.tracks, width: String(width), n0: String(n0) };
}

export function blankCell() {
  return { digits: Object.fromEntries(trackNames.map(name => [name, 0])),
    literal: null, display: null, cursor: false, binReady: false,
    wave: false, arm: false, modeDelay: false, head: null };
}

const compare = (x, y) => x < y ? -1 : x > y ? 1 : 0;
function stepHead(table, cell, leftEnd, rightEnd, reference) {
  const row = table.rows[cell.head.state];
  const digits = cell.digits;
  const go = (state, move = 0, patch = {}) => ({ state, move, patch });
  const digit = (a, value) => ({ digits: { ...digits, [a]: value } });
  if (!row) return go(null);
  switch (row.op) {
    case 'home': return leftEnd ? go(row.target) : go(cell.head.state, -1);
    case 'jump': return go(row.next);
    case 'seekRight': return rightEnd ? go(row.next) : go(cell.head.state, 1);
    case 'launch':
      return rightEnd ? go(null) : go(row.next, 1, { literal: row.bit });
    case 'stop': case 'abort': return go(null);
    case 'ready': return go(row.next, 0, { binReady: true });
    case 'mark': return go(row.next, 0, { cursor: true });
    case 'flip': return go(row.next, 0, digit(row.a, digits[row.a] ^ 1));
    case 'ifodd': return go((digits[row.a] & 1) ? row.yes : row.no);
    case 'zeroTail':
      return rightEnd ? go(row.next, 0, digit(row.a, 0))
        : go(cell.head.state, 1, digit(row.a, 0));
    case 'constant':
      if (rightEnd) {
        return row.last ? go(row.next, 0, digit(row.a, row.digit)) : go(row.overflow);
      }
      return go(row.more, 1, digit(row.a, row.digit));
    case 'compare': {
      const expected = row.immediate ?? (row.b === null ? 0 : digits[row.b]);
      const m = compare(digits[row.a], expected) || row.m;
      return rightEnd ? go(row.targets[m + 1]) : go(row.ids[m + 1], 1);
    }
    case 'cursor': {
      if (!cell.cursor) return rightEnd ? go(null) : go(cell.head.state, 1);
      if (row.action === 'next') {
        return rightEnd ? go(row.targets[1], 0, { cursor: false })
          : go(row.targets[2], 1, { cursor: false });
      }
      if (row.action === 'read_ref') return go(row.targets[Number(reference)]);
      if (row.action === 'read_literal') {
        const index = cell.literal === null ? 0 : cell.literal + 1;
        return go(row.targets[index], 0, index ? {} : { cursor: false });
      }
      return go(row.targets[0], 0, { display: Number(row.action.at(-1)) });
    }
    case 'sweep': {
      const x = digits[row.dest], y = row.src === null ? 0 : digits[row.src];
      let value, carry = 0;
      switch (row.action) {
        case 'inc': value = x + row.m; break;
        case 'dec': value = x - row.m; carry = Number(value < 0); break;
        case 'add': value = x + y + row.m; break;
        case 'shl': value = 2 * x + row.m; break;
        case 'shr': value = (x >> 1) + (radix / 2) * row.m; carry = x & 1; break;
        case 'copy': value = y; break;
        case 'clear': value = 0; break;
        default: throw new Error('unknown sweep');
      }
      carry ||= Number(value >= radix);
      const patch = digit(row.dest, (value + radix) % radix);
      if (row.action === 'shr') {
        return leftEnd ? go(row.next, 0, patch) : go(row.ids[carry], -1, patch);
      }
      return rightEnd ? go(carry ? row.abort : row.next, 0, patch)
        : go(row.ids[carry], 1, patch);
    }
    default: throw new Error('unknown row kind ' + row.op);
  }
}

// Clean-machine runner. Jump directly to the head while holding tape symbols;
// each iteration accounts for the two synchronous cadence rounds.
export function runReader(table, reference, setup = {}) {
  const cells = Array.from({ length: reference.length }, blankCell);
  if (!cells.length) return { cells, transitions: 0, rounds: 0, head: null, trace: {} };
  if (setup.digits) {
    for (const [track, value] of Object.entries(setup.digits)) {
      const symbols = [...BigInt(value).toString(16)].reverse();
      if (symbols.length > cells.length) throw new RangeError('setup exceeds tape');
      symbols.forEach((symbol, i) => { cells[i].digits[track] = Number.parseInt(symbol, 16); });
    }
  }
  let pos = 0, state = setup.state ?? table.start, transitions = 0;
  const trace = {};
  const max = setup.max ?? 2_000_000;
  while (state !== null && transitions < max) {
    const cell = cells[pos];
    cell.head = { state, slow: false };
    const result = stepHead(table, cell, pos === 0, pos === cells.length - 1, reference[pos]);
    if (setup.trace) trace[state] = (trace[state] ?? 0) + 1;
    Object.assign(cell, result.patch, { head: null });
    state = result.state;
    pos += result.move;
    if (pos < 0 || pos >= cells.length) throw new Error('escaped work barriers');
    transitions++;
  }
  return { cells, transitions, rounds: 2 * transitions, head: state, trace };
}

export function literalValue(cells, track) {
  let n = 0n;
  for (let i = cells.length - 1; i >= 0; i--) n = BigInt(radix) * n + BigInt(cells[i].digits[track]);
  return n;
}

// One decoded logical update. Directional head requests always refer to old
// rows. Work changes at the source except for the delivered head and its phase.
export function proposeReceiver(table, triple, reference, probes) {
  const [l, c, r] = triple;
  const wall = probes.wall.slice(0, 12).every(Boolean) ? Boolean(probes.wall[12]) : c.wall;
  const mode = probes.mode.slice(0, 3).every(Boolean) ?
    !(probes.mode[3] && probes.mode[4]) : c.mode;
  if (c.wall || wall) {
    return { wall, mode, work: blankCell() };
  }
  const wave = Boolean(l.wall ? l.mode : l.work.wave);
  if (!wave) return { wall, mode, work: blankCell() };
  const modeDelay = Boolean(l.wall && l.mode);
  const arm = modeDelay && !c.work.modeDelay;
  function request(site, leftEnd, rightEnd) {
    if (site.wall || !site.work.wave || !site.work.head) return null;
    if (site.work.head.slow) return { state: site.work.head.state, move: 0, slow: false, patch: {} };
    const result = stepHead(table, site.work, leftEnd, rightEnd, site.reference);
    return { ...result, slow: true };
  }
  // For an incoming lateral request, the required end test on its destination
  // side is false. Its opposite end test is carried by the old cell's input.
  // The latter is only relevant to a move away from that end. A destination
  // can recover it by using the source's previous boundary-marker convention
  // below: moving toward us never branches on the opposite end test.
  const own = request({ ...c, reference }, l.wall, r.wall);
  const fromLeft = request(l, false, c.wall);
  const fromRight = request(r, c.wall, false);
  const incoming = [
    own?.move === 0 ? own : null, fromLeft?.move === 1 ? fromLeft : null,
    fromRight?.move === -1 ? fromRight : null,
  ].filter(x => x?.state !== null && x !== null);
  if (c.work.arm && l.wall && c.work.wave) incoming.push({ state: table.start, slow: false });
  const head = incoming.length === 1 ? { state: incoming[0].state, slow: incoming[0].slow } : null;
  return { wall, mode, work: { ...c.work, ...own?.patch, wave, arm, modeDelay, head } };
}

if (process.argv[1] && process.argv[1].endsWith('receiver-machine.mjs')) {
  const [, , width = '10000000000', n0 = '1000000', output] = process.argv;
  const table = compileReader(width, n0);
  if (output) writeFileSync(output, JSON.stringify(table, null, 2) + '\n');
  process.stdout.write(JSON.stringify({
    routineStates: table.routineStates, launchStates: table.launchStates,
    total: Object.keys(table.rows).length, radixTracks: trackNames.length,
    rowKinds: Object.fromEntries([...new Set(Object.values(table.rows).map(row => row.op))]
      .sort().map(op => [op, Object.values(table.rows).filter(row => row.op === op).length])),
  }) + '\n');
}


export {stepHead};
