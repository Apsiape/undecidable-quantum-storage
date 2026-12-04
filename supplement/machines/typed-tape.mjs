import { readFileSync } from 'node:fs';
import { halfALU } from './evaluator-primitives.mjs';

export const ISA = Object.freeze({
  format: 'typed word tape rows v1',
  bytesPerRow: 16,
  rowsPerQuoteBlock: 64,
  byteOrder: 'little endian',
  row: ['opcode:u8', 'move:u8', 'dest:u8', 'a:u8', 'b:u8', 'alu:u8',
    'immediate:u16', 'next:u32', 'zero:u32'],
  moveCodes: ['stay', 'left', 'right'],
  opcodes: ['PASS', 'SET', 'WORD', 'TEST', 'FLAGS', 'SEEK', 'SEEK_WORD', 'PUBLISH', 'LATCH', 'GEOMETRY', 'QUOTE', 'TAG', 'TAG_OUT', 'U_TABLE'],
  alu: ['COPY', 'AND', 'OR', 'XOR', 'NOT', 'ADD', 'SHL', 'SHR', 'EQ', 'LT', 'ZERO', 'POPCOUNT'],
  slots: ['input.0', 'input.1', 'input.2', 'result', 'a', 'b', 'r', 'work'],
  headless: 0,
  reject: 1,
  firstRow: 2,
  flagsDomain: 10368,
  flags: ['three input tags in radix 6', 'result tag in radix 6', 'three invalid bits'],
  selectorRules: {
    PASS: 'move and next', SET: 'dest, immediate, move and next',
    WORD: 'dest, a, b, alu, move and next', TEST: 'a, move, next and zero',
    FLAGS: 'immediate in [0,10368), move and next',
    SEEK: 'immediate and next; no movement override; search mode direction compares pi to u+immediate',
    SEEK_WORD: 'a and next; no movement override; direction compares pi to the word',
    PUBLISH: 'write result-live bit from the test of slot a, move and next',
    LATCH: 'dest, immediate 0..11; read one old external or parameter latch',
    GEOMETRY: 'dest, immediate 0..41; read one named shared geometry literal',
    QUOTE: 'dest, a; read 64 packed 128-bit rows at the zero-based block in slot a; outside the quote returns zero',
    TAG: 'dest, immediate 0..6; read one packed tag or invalid bit',
    TAG_OUT: 'a; set result tag from slot a; reject if not in 0..5',
    U_TABLE: 'dest, a, immediate 0..2; read column of U at row (state*5+symbol) in slot a',
  },
  reservedOperands: 'Unused fields must be zero. Any malformed row issues stationary reject.',
  geometryNames: ['T', 'P', 'q', 'A', 'B', 'H0', 'd0', 's0', 'endShrink0', 'endShrink1', 'sc',
    'verifyStart', 'M', 'threshold', 'bias', 'addrEnd', 'ordinaryEnd', 'wrapMiddle', 'residueShift',
    'growStride', 'growAttackEnd', 'firstRepeat', 'C', 'P0', 'u', 'start', 'bodyLength',
    'addressBits', 'clockBits', 'headBits', 'flagsBits', 'counterBits', 'Q', 'F',
    'total', 'quoteBytes', 'U_initial', 'U_halt', 'w', 'quoteBase', 'quoteBlocks', 'evaluatorSteps'],
  tieOrder: ['stationary', 'from left', 'from right'],
  movingSlots: [4, 5, 6],
});

const names = ISA.opcodes, aluc = ISA.alu;
const ALLOWED = {
  PASS: ['move', 'next'], SET: ['move', 'dest', 'immediate', 'next'],
  WORD: ['move', 'dest', 'a', 'b', 'alu', 'next'], TEST: ['move', 'a', 'next', 'zero'],
  FLAGS: ['move', 'immediate', 'next'], SEEK: ['immediate', 'next'], SEEK_WORD: ['a', 'next'],
  PUBLISH: ['move', 'a', 'next'],
  LATCH: ['move', 'dest', 'immediate', 'next'], GEOMETRY: ['move', 'dest', 'immediate', 'next'],
  QUOTE: ['move', 'dest', 'a', 'next'], TAG: ['move', 'dest', 'immediate', 'next'],
  TAG_OUT: ['move', 'a', 'next'], U_TABLE: ['move', 'dest', 'a', 'immediate', 'next'],
};
const widths = { move: 1, dest: 1, a: 1, b: 1, alu: 1, immediate: 2, next: 4, zero: 4 };
const keys = Object.keys(widths);
const registerCount = ISA.slots.length;

export function rowBytes(rows) {
  const bytes = Buffer.alloc(rows.length * ISA.bytesPerRow);
  for (const [index, { op, ...row }] of rows.entries()) {
    const code = names.indexOf(op);
    if (code < 0) throw new Error('unknown row ' + op);
    for (const key of Object.keys(row)) {
      if (!ALLOWED[op].includes(key)) throw new Error('inactive operand ' + key + ' in ' + op);
    }
    let at = index * ISA.bytesPerRow;
    bytes[at++] = code;
    for (const key of keys) {
      const value = key === 'alu' && row[key] !== undefined ? aluc.indexOf(row[key]) : row[key] ?? 0;
      const width = widths[key];
      if (!Number.isInteger(value) || value < 0 || value >= 2 ** (8 * width)) throw new Error('bad ' + key);
      bytes.writeUIntLE(value, at, width);
      at += width;
    }
  }
  for (let pc = 2; pc < rows.length + 2; pc++) if (decodeTapeRow(bytes, pc) === null) {
    throw new Error('encoded row rejected at pc=' + pc);
  }
  return bytes;
}

export function decodeTapeRow(bytes, pc) {
  if (bytes.length % ISA.bytesPerRow !== 0 || !Number.isInteger(pc) || pc < 2) return null;
  const domain = bytes.length / ISA.bytesPerRow + 2;
  if (pc >= domain) return null;
  let at = (pc - 2) * ISA.bytesPerRow;
  const op = names[bytes[at++]];
  if (op === undefined) return null;
  const row = { op };
  for (const key of keys) {
    const width = widths[key];
    row[key] = bytes.readUIntLE(at, width);
    at += width;
    if (!ALLOWED[op].includes(key) && row[key] !== 0) return null;
  }
  if (row.move > 2 || row.dest >= registerCount || row.a >= registerCount || row.b >= registerCount ||
      row.alu >= aluc.length || row.next >= domain || row.zero >= domain ||
      (op === 'FLAGS' && row.immediate >= ISA.flagsDomain) ||
      (op === 'LATCH' && row.immediate >= 12) ||
      (op === 'GEOMETRY' && row.immediate >= ISA.geometryNames.length) ||
      (op === 'TAG' && row.immediate >= 7) ||
      (op === 'U_TABLE' && row.immediate >= 3)) return null;
  row.move = [0, -1, 1][row.move];
  row.alu = aluc[row.alu];
  return row;
}

export function quotedTape(path = './LISTINGS/structural-quote.hex') {
  const hex = readFileSync(new URL(path, import.meta.url), 'ascii').replace(/\s+/g, '');
  if (!/^(?:[0-9a-f]{2})+$/i.test(hex)) throw new Error('invalid quoted row string');
  return Buffer.from(hex, 'hex');
}

export function nativeALU(width) {
  if (!Number.isInteger(width) || width < 4) throw new RangeError('word width must be at least four');
  const mask = (1n << BigInt(width)) - 1n;
  return (op, a, b) => {
    switch (op) {
      case 'COPY': return a;
      case 'AND': return a & b;
      case 'OR': return a | b;
      case 'XOR': return a ^ b;
      case 'NOT': return mask ^ a;
      case 'ADD': return (a + b) & mask;
      case 'SHL': return (a << 1n) & mask;
      case 'SHR': return a >> 1n;
      case 'EQ': return BigInt(a === b);
      case 'LT': return BigInt(a < b);
      case 'ZERO': return BigInt(a === 0n);
      case 'POPCOUNT': {
        let pop = 0n;
        for (let bits = a; bits !== 0n; bits &= bits - 1n) pop++;
        return pop;
      }
      default: throw new Error('bad ALU code');
    }
  };
}

export function liftedALU(halfWidth) {
  const alu = halfALU(halfWidth);
  return (op, a, b) => alu.join(alu.op(op, alu.parts(a), alu.parts(b)));
}

export function tapeInterval(P0, P) {
  const start = 2n * P0, end = 3n * P0;
  return { start, end, u: P / 2n };
}
const active = (cell, interval) => cell !== null && cell.pi >= interval.start && cell.pi < interval.end;

export function tapeIntent(cell, machine) {
  const { interval, decode, alu, wordMask, quoteBlocks, literals, uLookup } = machine;
  if (!active(cell, interval) || cell['tape.head'] === 0) return null;
  const { ['tape.head']: oldPC, ['tape.words']: words, ['tape.flags']: flags } = cell;
  const row = decode(oldPC);
  const reject = { head: 1, dx: 0, words, flags, invalid: cell.invalid };
  if (row === null) return reject;
  let head = row.next, dx = row.move, changed = words, outFlags = flags, invalid = cell.invalid;
  const set = (selector, value) => {
    changed = words.slice();
    changed[selector] = value & wordMask;
  };
  switch (row.op) {
    case 'PASS': break;
    case 'SET': set(row.dest, BigInt(row.immediate)); break;
    case 'WORD': set(row.dest, alu(row.alu, words[row.a], words[row.b])); break;
    case 'TEST': if (words[row.a] === 0n) head = row.zero; break;
    case 'FLAGS': outFlags = row.immediate; break;
    case 'PUBLISH': invalid = Number(words[row.a] !== 0n); break;
    case 'LATCH': set(row.dest, row.immediate < 3 ? cell.external[row.immediate] : cell.parameter[row.immediate - 3]); break;
    case 'GEOMETRY': set(row.dest, literals[row.immediate]); break;
    case 'QUOTE': set(row.dest, words[row.a] < BigInt(quoteBlocks.length) ? quoteBlocks[Number(words[row.a])] : 0n); break;
    case 'TAG': {
      const power = row.immediate < 4 ? 6 ** row.immediate : 6 ** 4 * 2 ** (row.immediate - 4);
      set(row.dest, BigInt(Math.floor(flags / power) % (row.immediate < 4 ? 6 : 2)));
      break;
    }
    case 'TAG_OUT': {
      if (words[row.a] >= 6n) return reject;
      outFlags = flags + 6 ** 3 * (Number(words[row.a]) - Math.floor(flags / 6 ** 3) % 6);
      break;
    }
    case 'U_TABLE': set(row.dest, uLookup(words[row.a], row.immediate)); break;
    case 'SEEK':
    case 'SEEK_WORD': {
      const target = row.op === 'SEEK' ? interval.u + BigInt(row.immediate) : words[row.a];
      if (cell.pi !== target) {
        head = oldPC;
        dx = cell.pi < target ? 1 : -1;
      }
      break;
    }
    default: throw new Error('unreachable opcode');
  }
  return { head, dx, words: changed, flags: outFlags, invalid };
}

export function makeTapeMachine(bytes, width, interval, lowerWidth = null, literals = [], uLookup = () => 0n) {
  if (lowerWidth !== null && width !== 2 * lowerWidth) throw new RangeError('two equal halves required');
  const domain = bytes.length / ISA.bytesPerRow + 2;
  if (!Number.isInteger(domain)) throw new RangeError('incomplete row');
  const rows = Array.from({ length: domain }, (_, pc) => decodeTapeRow(bytes, pc));
  const quoteBlocks = [];
  const blockBytes = ISA.bytesPerRow * ISA.rowsPerQuoteBlock;
  for (let i = 0; i < bytes.length; i += blockBytes) {
    let value = 0n;
    for (let j = Math.min(bytes.length, i + blockBytes) - 1; j >= i; j--) {
      value = (value << 8n) | BigInt(bytes[j]);
    }
    quoteBlocks.push(value);
  }
  if (literals.length !== 0 && width < 8 * blockBytes) throw new RangeError('word cannot hold a quotation block');
  return { interval, Q: domain, quoteBlocks, literals, uLookup, decode: pc => rows[pc] ?? null,
    alu: lowerWidth === null ? nativeALU(width) : liftedALU(lowerWidth),
    wordMask: (1n << BigInt(width)) - 1n };
}

function incoming(from, to, delta, machine) {
  if (!active(from, machine.interval) || from.tau !== to.tau ||
      from.pi + BigInt(delta) !== to.pi) return null;
  const candidate = tapeIntent(from, machine);
  return candidate !== null && candidate.dx === delta && candidate.head !== 0 ? candidate : null;
}

export function compactTapePatch([left, center, right], machine) {
  if (center === null) return {};
  if (!active(center, machine.interval)) return { 'tape.head': 0 };
  const own = tapeIntent(center, machine);
  const winner = (own && own.dx === 0 && own.head !== 0 ? own : null) ??
    incoming(left, center, 1, machine) ?? incoming(right, center, -1, machine);
  const localWords = own?.words ?? center['tape.words'];
  const merged = winner?.words === localWords || winner === null ? localWords : localWords.slice();
  if (merged !== localWords) {
    for (const i of ISA.movingSlots) merged[i] = winner.words[i];
  }
  return {
    'tape.head': winner?.head ?? 0,
    'tape.words': merged,
    'tape.flags': own?.flags ?? center['tape.flags'],
    invalid: own?.invalid ?? center.invalid,
  };
}
