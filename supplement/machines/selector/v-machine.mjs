import { readFileSync, writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

export const registers = ['N', 'B', 'PC', 'OP', 'YES', 'NO', 'TMP', 'X', 'Y', 'Z'];
const symbols = ['_', '1', '|', '$', '@'];

function counterInterpreter() {
  const code = {};
  const inc = (label, register, next) => { code[label] = ['inc', register, next]; };
  const dec = (label, register, yes, no) => { code[label] = ['dec', register, yes, no]; };
  const jump = (label, next) => { code[label] = ['jump', next]; };
  const clear = (label, reg, next) => dec(label, reg, label, next);
  const move = (label, from, to, next) => {
    dec(label, from, label + '.bump', next);
    inc(label + '.bump', to, label);
  };
  function divide(label, zero, one) {
    // TMP is initially zero. Consume B in pairs, accumulating the quotient.
    dec(label, 'B', label + '.odd', label + '.even_return');
    dec(label + '.odd', 'B', label + '.pair', label + '.odd_return');
    inc(label + '.pair', 'TMP', label);
    move(label + '.even_return', 'TMP', 'B', zero);
    move(label + '.odd_return', 'TMP', 'B', one);
  }
  function field(label, reg, next) {
    divide(label, next, label + '.stroke');
    if (reg === null) jump(label + '.stroke', label);
    else inc(label + '.stroke', reg, label);
  }

  // N initially contains m. X counts complete even divisions, B the quotient.
  dec('valuation', 'N', 'valuation.restore', 'valuation.zero');
  jump('valuation.zero', 'valuation.zero');
  inc('valuation.restore', 'N', 'valuation.pair');
  dec('valuation.pair', 'N', 'valuation.second', 'valuation.even');
  dec('valuation.second', 'N', 'valuation.quotient', 'valuation.odd');
  inc('valuation.quotient', 'B', 'valuation.pair');
  move('valuation.even', 'B', 'N', 'valuation.increment');
  inc('valuation.increment', 'X', 'valuation.pair');
  clear('valuation.odd', 'B', 'valuation.answer');
  move('valuation.answer', 'X', 'N', 'loop');

  clear('loop', 'B', 'copy');
  dec('copy', 'N', 'copy.bumpB', 'copy.restoreN');
  inc('copy.bumpB', 'B', 'copy.bumpTmp');
  inc('copy.bumpTmp', 'TMP', 'copy');
  move('copy.restoreN', 'TMP', 'N', 'select');
  dec('select', 'PC', 'skip.0', 'clear.0');
  field('skip.0', null, 'skip.1');
  field('skip.1', null, 'skip.2');
  field('skip.2', null, 'select');
  // Saturate opcode at 7 to reject the rest of the unassigned codes.
  clear('clear.0', 'YES', 'clear.1');
  clear('clear.1', 'NO', 'opcode.0');
  for (let i = 0; i <= 6; i++) {
    divide('opcode.' + i, i === 0 ? 'HALT' : 'opcode.set.' + i,
      i === 6 ? 'HALT' : 'opcode.' + (i + 1));
    if (i > 0) inc('opcode.set.' + i, 'OP', i === 1 ? 'target.yes' : 'opcode.set.' + (i - 1));
  }
  field('target.yes', 'YES', 'target.no');
  field('target.no', 'NO', 'dispatch.1');
  for (let i = 1; i <= 6; i++) {
    const step = 'dispatch.' + i;
    dec(step, 'OP', step + '.check', 'HALT');
    dec(step + '.check', 'OP', step + '.restore', step + '.apply');
    inc(step + '.restore', 'OP', i === 6 ? 'HALT' : 'dispatch.' + (i + 1));
    if (i <= 3) inc(step + '.apply', registers[6 + i], 'jump.yes');
    else dec(step + '.apply', registers[3 + i], 'jump.yes', 'jump.no');
  }
  move('jump.yes', 'YES', 'PC', 'loop');
  move('jump.no', 'NO', 'PC', 'loop');
  return code;
}

// A row is [next state, letter to write, movement (-1/0/+1)], indexed
// by the old symbol. Unused entries are explicitly filled with HALT.
export function makeSelectorTable() {
  const code = counterInterpreter();
  const rows = {};
  const halts = symbols.map(symbol => ['HALT', symbol, 0]);
  const row = (state, cases) => {
    if (Object.hasOwn(rows, state)) throw new Error('duplicate state ' + state);
    rows[state] = symbols.map((symbol, i) => cases[symbol] ?? halts[i]);
  };
  const same = (next, movement) => Object.fromEntries(
    symbols.map(symbol => [symbol, [next, symbol, movement]]),
  );
  const end = registers.length - 1;
  row('INIT', { '_': ['setup.0', '@', 1], '1': ['unary.scan', '@', 1] });
  row('unary.scan', { '1': ['unary.scan', '1', 1], '_': ['setup.0', '1', 1] });
  for (let i = 0; i <= end; i++) {
    row('setup.' + i, {
      '_': [i === end ? 'go.valuation' : 'setup.' + (i + 1), i === end ? '$' : '|', i === end ? -1 : 1],
    });
  }
  row('HALT', {});
  const ret = new Set(['valuation']);
  for (const [label, [op, reg, yes, no]] of Object.entries(code)) {
    if (op === 'jump') {
      row(label, same(reg, 0));
      continue;
    }
    const count = registers.indexOf(reg);
    if (count < 0) throw new Error('unknown register ' + reg);
    ret.add(yes);
    if (no) ret.add(no);
    for (let i = count; i >= 0; i--) {
      const seek = label + '.seek.' + i;
      const boundary = i > 0 ? [label + '.seek.' + (i - 1), '|', 1] : op === 'inc'
        ? [label + '.carry.bar', '1', 1] : [label + '.inspect', '|', -1];
      row(seek, {
        '1': [seek, '1', 1], '|': boundary,
        '$': i !== 0 ? undefined : op === 'inc' ? [label + '.tail', '1', 1] : [label + '.inspect', '$', -1],
      });
    }
    row(label, { '@': [label + '.seek.' + count, '@', 1] });
    if (op === 'inc') {
      const carry = (symbol, name) => row(label + '.carry.' + name, {
        '1': [label + '.carry.one', symbol, 1], '|': [label + '.carry.bar', symbol, 1],
        '$': [label + '.tail', symbol, 1],
      });
      carry('1', 'one');
      carry('|', 'bar');
      row(label + '.tail', { '_': ['go.' + yes, '$', -1] });
    } else {
      const take = label + '.take', advance = label + '.advance';
      row(label + '.inspect', {
        '1': [take, '1', 1], '|': ['go.' + no, '|', -1], '@': [no, '@', 0],
      });
      for (const [symbol, name] of [['1', 'one'], ['|', 'bar'], ['$', 'end']]) {
        row(label + '.put.' + name, {
          '1': [symbol === '$' ? label + '.erase' : advance, symbol, 1],
          '|': [symbol === '$' ? label + '.erase' : advance, symbol, 1],
        });
      }
      row(take, {
        '1': [label + '.put.one', '1', -1], '|': [label + '.put.bar', '|', -1],
        '$': [label + '.put.end', '$', -1],
      });
      row(advance, { '1': [take, '1', 1], '|': [take, '|', 1] });
      row(label + '.erase', { '$': ['go.' + yes, '_', -1] });
    }
  }
  for (const next of ret) row('go.' + next, {
    '@': [next, '@', 0], '1': ['go.' + next, '1', -1],
    '|': ['go.' + next, '|', -1], '$': ['go.' + next, '$', -1],
  });
  const states = Object.keys(rows);
  const index = new Map(states.map((name, i) => [name, i]));
  for (const entries of Object.values(rows)) {
    for (const [next, write, movement] of entries) {
      if (!index.has(next) || !symbols.includes(write) || ![-1, 0, 1].includes(movement)) {
        throw new Error('invalid target/letter/move ' + [next, write, movement]);
      }
    }
  }
  return {
    format: 'one-ended deterministic TM v1',
    blank: '_', input: '1', initial: 'INIT', halt: 'HALT', symbols, states,
    rows, counterProgram: code, registers,
    wordLatches: ['mode', 'mask', 'threshold', 'head', 'state', 'plane.1', 'plane.|', 'plane.$', 'plane.@'],
  };
}

export function loadUniversalTable() {
  return JSON.parse(readFileSync(new URL('LISTINGS/V.json', import.meta.url), 'utf8'));
}

export function encodeCounterProgram(program) {
  let n = 0n, position = 0n;
  for (const [op, yes = 0, no = 0] of program) {
    for (const field of [op, yes, no]) {
      if (!Number.isSafeInteger(field) || field < 0) throw new RangeError('invalid field');
      const value = BigInt(field);
      n |= ((1n << value) - 1n) << position;
      position += value + 1n;
    }
  }
  return n;
}

export function unaryConfiguration(n, table = loadUniversalTable()) {
  if (!Number.isSafeInteger(n) || n < 0) throw new RangeError('invalid unary input');
  return { tape: Array(n).fill(table.input), head: 0, state: table.initial, steps: 0 };
}

export function stepUniversal(config, table) {
  if (config.state === table.halt) return;
  const old = config.tape[config.head] ?? table.blank;
  const [next, write, dx] = table.rows[config.state][table.symbols.indexOf(old)];
  config.tape[config.head] = write;
  config.state = next;
  config.head = Math.max(0, config.head + dx);
  config.steps++;
}

export function packedUniversal(table = loadUniversalTable()) {
  const alphabet = table.symbols.filter(symbol => symbol !== table.blank);
  const rows = Object.fromEntries(table.states.map(state => [state,
    Object.fromEntries(table.symbols.map((symbol, i) => [symbol, table.rows[state][i]])),
  ]));
  return { ...table, rows, symbols: alphabet };
}

export function encodeUniversalLatches(lambda, table) {
  const mode = { SEARCH: 0n, LOCKED: 1n, halted: 2n }[lambda.mode];
  if (mode === undefined) throw new RangeError('invalid mode');
  const state = lambda.state === undefined ? 0 : table.states.indexOf(lambda.state);
  if (state < 0) throw new RangeError('invalid U state');
  return [mode, lambda.mu ?? 0n, lambda.threshold ?? 0n, lambda.head ?? 0n, BigInt(state),
    ...table.symbols.filter(symbol => symbol !== table.blank).map(symbol => lambda.planes?.[symbol] ?? 0n)];
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const table = makeSelectorTable();
  const { rows, ...header } = table;
  const metadata = JSON.stringify(header, null, 2);
  const matrix = Object.entries(rows).map(([state, entries]) =>
    '    ' + JSON.stringify(state) + ': ' + JSON.stringify(entries)).join(',\n');
  writeFileSync(new URL('LISTINGS/V.json', import.meta.url),
    metadata.slice(0, -2) + ',\n  "rows": {\n' + matrix + '\n  }\n}\n');
  console.log('V states=' + table.states.length + ' letters=' + symbols.length +
    ' rows=' + table.states.length * symbols.length + ' parameter words=' + table.wordLatches.length);
}
