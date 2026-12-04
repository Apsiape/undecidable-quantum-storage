import { readFileSync, writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { emitRepresentedHeadUpdate } from './represented-tape.mjs';
import { repetitionPlan } from './native-machine.mjs';
import { loadListing, packetCodec } from './packet-machine.mjs';
import { geometryRegisters, structuralOps, structuralProgram } from './structural-tape.mjs';
import { ISA, makeTapeMachine, rowBytes, tapeInterval } from './typed-tape.mjs';
import { loadUniversalTable } from './universal-machine.mjs';

const D = 7, A = 4, B = 5, R = 6;
const format = loadListing('serializer');
const table = loadUniversalTable();
const stateIndex = new Map(table.states.map((name, index) => [name, index]));
const letterIndex = new Map(table.symbols.map((name, index) => [name, index]));
const K = table.wordLatches.length, S = ISA.slots.length;
const allowedReadOnlyBits = 128 * ISA.rowsPerQuoteBlock;

const uRows = table.states.flatMap(state => table.rows[state].map(([next, write, dx]) =>
  [stateIndex.get(next), letterIndex.get(write), dx === 0 ? 0 : dx < 0 ? 1 : 2].map(BigInt),
));
const UROM = (i, column) => i >= BigInt(uRows.length) ? 0n : uRows[Number(i)][column];

const shape = format.fields.flatMap(field => Array.from(
  { length: field.name === 'tape.words' ? S : field.repeat === 'K' ? K : field.repeat ?? 1 },
  (_, i) => ({ ...field, id: field.repeat ? field.name + '.' + i : field.name }),
));

function emitCompact(m, core) {
  const { records, out, geometry: g, consts: k, divide, add, sub, gt, lt, eq, and, or, not, residue } = core;
  function slot(id) { return m.slot('compact.' + id); }
  function record(stem, fields) { return m.record('compact.' + stem, fields); }
  function literal(dest, name) {
    const immediate = ISA.geometryNames.indexOf(name);
    if (immediate < 0) throw new Error('unknown geometry literal ' + name);
    m.seek(dest);
    m.line('GEOMETRY', { dest: D, immediate });
  }
  for (const name of ISA.geometryNames) if (!(name in g)) g[name] = slot('geometry.' + name);

  const p = record('packet', ['ptr', 'tag', 'word', 'mask', 'left', 'test', 'value', 'abs', 'width',
    'end', 'sum', 'selected']);
  const consts = record('literal', ['three', 'six', 'four']);
  const boot = record('promotion', ['index', 'test', 'seen', 'next', 'write', 'direction',
    'temporary', 'flips', 'z0', 'z1', 'z2', 'zLo', 'zHi']);
  const promoted = table.wordLatches.map((name) => [slot('lambda.' + name + '.lo'), slot('lambda.' + name + '.hi')]);
  const [mode, mask, threshold, head, state, ...planes] = promoted;
  const packetRecords = [0, 1, 2, 3].map(index => Object.fromEntries(shape.map(field => {
    const key = field.name === 'pi' ? 'address' : field.name;
    const old = records[index], coreScalar = old && field.name === field.id && Object.hasOwn(old, key);
    const stem = 'tuple.' + index + '.' + field.id;
    const parts = field.type === 'letter' ? ['tag', 'lo', 'hi'] : field.type === 'word' ? ['lo', 'hi'] : ['value'];
    return [field.id, coreScalar ? [old[key]] : parts.map(part => slot(stem + '.' + part))];
  })));
  const [left, center, right, result] = packetRecords;
  const sizeName = {
    T: 'T', '16*P0': 'addrEnd', Q: 'Q', F: 'F',
  };
  const widthName = {
    T: 'clockBits', '16*P0': 'addressBits', Q: 'headBits', F: 'flagsBits', 'M+1': 'counterBits',
  };

  function compareImmediate(dest, reg, value) {
    m.set(p.value, value);
    eq(dest, reg, p.value);
  }
  function ifCode(reg, value, yes, no) {
    compareImmediate(p.test, reg, value);
    m.test(p.test, yes, no);
  }
  function at(pointer) {
    m.seek(pointer);
    m.line('WORD', { alu: 'COPY', dest: A, a: D });
    m.line('SEEK_WORD', { a: A });
  }
  function capture(dest, which) {
    m.seek(dest);
    m.line('WORD', { alu: 'COPY', dest: D, a: which });
  }
  function sample(input) {
    at(p.ptr);
    m.line('TAG', { dest: B, immediate: input });
    m.line('WORD', { alu: 'COPY', dest: R, a: input });
    capture(p.tag, B);
    capture(p.word, R);
    add(p.ptr, p.ptr, k.one);
  }
  function putTag(tag, payload) {
    // Loading moving b,r leaves a free for the dynamic seek.
    m.seek(tag);
    m.line('WORD', { alu: 'COPY', dest: B, a: D });
    m.seek(payload);
    m.line('WORD', { alu: 'COPY', dest: R, a: D });
    at(p.ptr);
    m.line('TAG_OUT', { a: B });
    m.line('WORD', { alu: 'COPY', dest: 3, a: R });
    add(p.ptr, p.ptr, k.one);
  }

  function copyQuote() {
    m.block('quote-copy', label => {
      m.seek(g.quoteBlocks);
      m.line('WORD', { alu: 'COPY', dest: B, a: D });
      at(g.quoteBase);
      m.line('SET', { dest: A, immediate: 0 });
      m.mark(label('check'));
      m.line('WORD', { alu: 'LT', dest: R, a: A, b: B });
      m.line('TEST', { a: R, next: label('copy'), zero: label('end') });
      m.mark(label('copy'));
      m.line('FLAGS', { immediate: 0 });
      m.line('QUOTE', { dest: D, a: A });
      m.line('SET', { dest: R, immediate: 1 });
      m.line('WORD', { alu: 'ADD', dest: A, a: A, b: R, move: 2, next: label('check') });
      m.mark(label('end'));
    });
  }

  function loadLiterals() {
    for (const name of ISA.geometryNames) literal(g[name], name);
    m.set(k.zero, 0);
    m.set(k.one, 1);
    m.set(k.two, 2);
    m.set(consts.three, 3);

    m.set(consts.six, 6);
    m.set(consts.four, 4);
    add(k.epoch, g.M, k.one);
  }

  function promotion() {
    const lower = [...[boot.z0, boot.z1, boot.z2], ...promoted.map(([lo]) => lo)];
    lower.forEach((dest, immediate) => {
      m.seek(0);
      m.line('LATCH', { dest: R, immediate });
      capture(dest, R);
    });
    for (const [, high] of promoted) m.set(high, 0);
    m.set(boot.zLo, 0);
    m.set(boot.zHi, 0);
    m.block('promotion', label => {
      eq(boot.test, mode[0], k.two);
      m.test(boot.test, 'deadStop', label('testSearch'));
      m.mark(label('testSearch'));
      not(boot.test, mode[0]);
      m.test(boot.test, label('search'), label('locked'));

      m.mark(label('search'));
      m.word('XOR', boot.flips, boot.z0, boot.z1);
      m.word('XOR', boot.temporary, boot.z1, boot.z2);
      and(boot.flips, boot.flips, boot.temporary);
      m.word('POPCOUNT', boot.flips, boot.flips);
      gt(boot.test, boot.flips, threshold[0]);
      m.test(boot.test, label('lock'), label('stay'));
      m.mark(label('stay'));
      add(boot.temporary, mask[0], k.one);
      not(mask[1], boot.temporary);
      or(mask[0], mask[0], boot.temporary);
      m.copy(boot.zLo, boot.z0);
      m.go(label('end'));
      m.mark(label('lock'));
      for (const [lo] of promoted.slice(5)) m.set(lo, 0);
      m.copy(planes[0][0], mask[0]);
      m.copy(state[0], g.U_initial);
      m.set(head[0], 1);
      m.set(mode[0], 1);
      m.set(mask[0], 0);
      m.set(threshold[0], 0);
      m.go(label('end'));

      m.mark(label('locked'));
      m.set(boot.seen, 0);
      for (const [i, [lo]] of planes.entries()) {
        and(boot.test, lo, head[0]);
        m.branch(boot.test, () => m.set(boot.seen, i + 1));
      }
      m.word('SHL', boot.index, state[0]);
      m.word('SHL', boot.index, boot.index);
      add(boot.index, boot.index, state[0]);
      add(boot.index, boot.index, boot.seen);
      for (const [i, dest] of [boot.next, boot.write, boot.direction].entries()) {
        m.seek(boot.index);
        m.line('U_TABLE', { dest: R, a: D, immediate: i });
        capture(dest, R);
      }
      eq(boot.test, boot.next, g.U_halt);
      m.test(boot.test, 'deadStop', label('write'));
      m.mark(label('write'));
      m.copy(state[0], boot.next);
      for (const [i, [lo]] of planes.entries()) {
        m.word('NOT', boot.temporary, head[0]);
        and(lo, lo, boot.temporary);
        compareImmediate(boot.test, boot.write, i + 1);
        m.branch(boot.test, () => or(lo, lo, head[0]));
      }
      eq(boot.test, boot.direction, k.one);
      m.branch(boot.test, () => {
        eq(boot.test, head[0], k.one);
        m.branch(boot.test, () => {}, () => m.word('SHR', head[0], head[0]));
      });
      eq(boot.test, boot.direction, k.two);
      m.branch(boot.test, () => {
        m.word('SHL', head[0], head[0]);
        not(head[1], head[0]);
      });
      m.mark(label('end'));
    });
  }

  function requireEqual(src, value, failure, after) {
    ifCode(src, value, after, failure);
    m.mark(after);
  }
  function requireZero(src, failure, after) {
    m.test(src, failure, after);
    m.mark(after);
  }

  function getBits(input, dest, width, failure) {
    m.block('parse-bits', label => {
      if (typeof width === 'string') m.copy(p.left, g[width]);
      else m.set(p.left, width);
      m.set(dest, 0);
      m.set(p.mask, 1);
      m.mark(label('loop'));
      m.test(p.left, label('letter'), label('end'));
      m.mark(label('letter'));
      sample(input);
      requireEqual(p.tag, 2, failure, label('checkDigit'));
      m.test(p.word, label('nonzero'), label('shift'));
      m.mark(label('nonzero'));
      requireEqual(p.word, 1, failure, label('addBit'));
      or(dest, dest, p.mask);
      m.mark(label('shift'));
      m.word('SHL', p.mask, p.mask);
      sub(p.left, p.left, k.one);
      m.go(label('loop'));
      m.mark(label('end'));
    });
  }

  function getWord(input, dest, failure) {
    m.block('parse-word', label => {
      for (const [half, part] of dest.entries()) {
        sample(input);
        requireEqual(p.tag, 4 + half, failure, label('part' + half));
        m.copy(part, p.word);
      }
    });
  }

  function parse(input) {
    const bindings = records[input], fields = packetRecords[input];
    m.block('parse-packet', label => {
      m.set(bindings.live, 0);
      m.set(bindings.liveOutputs, 0);
      // An invalid body, any dead discriminant and canonical neutral all
      // denote the same dead value at the represented transition boundary.
      m.seek(0);
      m.line('TAG', { dest: R, immediate: 4 + input });
      m.line('TEST', { a: R, next: label('fail'), zero: label('read') });
      m.mark(label('read'));
      m.copy(p.ptr, g.start);
      sample(input);
      requireEqual(p.tag, 2, label('fail'), label('checkLive'));
      requireEqual(p.word, 1, label('fail'), label('readFields'));
      for (const field of shape) {
        const encoded = fields[field.id];
        if (field.type === 'scalar') {
          getBits(input, encoded[0], widthName[field.size] ?? 1, label('fail'));
          const size = field.size === '2' ? k.two : field.size === 'M+1' ? k.epoch : g[sizeName[field.size]];
          lt(p.test, encoded[0], size);
          m.test(p.test, label('accepted.' + field.id), label('fail'));
          m.mark(label('accepted.' + field.id));
        } else if (field.type === 'word') {
          getWord(input, encoded, label('fail'));
        } else {
          const [tag, lo, hi] = encoded;
          getBits(input, tag, 3, label('fail'));
          lt(p.test, tag, consts.six);
          m.test(p.test, label('validTag.' + field.id), label('fail'));
          m.mark(label('validTag.' + field.id));
          getWord(input, [lo, hi], label('fail'));
          m.test(tag, label('present.' + field.id), field.required ? label('fail') : label('empty.' + field.id));
          if (!field.required) {
            m.mark(label('empty.' + field.id));
            or(p.test, lo, hi);
            m.test(p.test, label('fail'), label('next.' + field.id));
          }
          m.mark(label('present.' + field.id));
          if (field.name === 'outputs') add(bindings.liveOutputs, bindings.liveOutputs, k.one);
          m.mark(label('next.' + field.id));
        }
      }
      m.set(bindings.live, 1);
      m.go(label('end'));
      m.mark(label('fail'));
      for (const id of ['tau', 'address', 'cn', 'leftLane', 'rightLane']) m.set(bindings[id], 0);
      m.mark(label('end'));
    });
  }

  function writeBits(src, width) {
    m.block('write-bits', label => {
      if (typeof width === 'string') m.copy(p.left, g[width]);
      else m.set(p.left, width);
      m.copy(p.word, src);
      m.mark(label('loop'));
      m.test(p.left, label('write'), label('end'));
      m.mark(label('write'));
      and(p.tag, p.word, k.one);
      putTag(k.two, p.tag);
      m.word('SHR', p.word, p.word);
      sub(p.left, p.left, k.one);
      m.go(label('loop'));
      m.mark(label('end'));
    });
  }

  function writeWord([lo, hi]) {
    m.set(p.tag, 4);
    putTag(p.tag, lo);
    m.set(p.tag, 5);
    putTag(p.tag, hi);
  }

  const copy = (dest, src) => dest.forEach((reg, i) => m.copy(reg, src[i]));
  const clear = dest => dest.forEach(reg => m.set(reg, 0));
  function neutralType(position, dest) {
    m.block('neutral-letter', label => {
      m.set(dest, 1);
      lt(p.test, position, g.start);
      m.test(p.test, label('end'), label('upper'));
      m.mark(label('upper'));
      sub(p.abs, position, g.start);
      lt(p.test, p.abs, g.bodyLength);
      m.test(p.test, label('body'), label('end'));
      m.mark(label('body'));
      for (const [i, [width, tag]] of wireShape().entries()) {
        if (typeof width === 'string') m.copy(p.width, g[width]);
        else m.set(p.width, width);
        lt(p.test, p.abs, p.width);
        m.test(p.test, label('hit' + i), label('skip' + i));
        m.mark(label('hit' + i));
        m.set(dest, tag);
        m.go(label('end'));
        m.mark(label('skip' + i));
        sub(p.abs, p.abs, p.width);
      }
      m.mark(label('end'));
    });
  }
  function wireShape() {
    const runs = [[1, 2]];
    for (const field of shape) {
      if (field.type === 'scalar') runs.push([widthName[field.size] ?? 1, 2]);
      if (field.type === 'letter') runs.push([3, 2], [1, 4], [1, 5]);
      if (field.type === 'word') runs.push([1, 4], [1, 5]);
    }
    const combined = [];
    for (const [width, tag] of runs) {
      const last = combined.at(-1);
      if (last && last[1] === tag && typeof last[0] === 'number' && typeof width === 'number') last[0] += width;
      else combined.push([width, tag]);
    }
    return combined;
  }

  function letterEqual(x, y, dest) {
    eq(dest, x[0], y[0]);
    for (let half = 1; half < 3; half++) {
      eq(p.sum, x[half], y[half]);
      and(dest, dest, p.sum);
    }
  }
  function vote(letters, dest, filler = false) {
    const [a, b, c] = letters;
    m.block('letter-vote', label => {
      letterEqual(a, b, p.test);
      m.test(p.test, label('a'), label('ac'));
      m.mark(label('ac'));
      letterEqual(a, c, p.test);
      m.test(p.test, label('a'), label('bc'));
      m.mark(label('bc'));
      letterEqual(b, c, p.test);
      m.test(p.test, label('b'), label('three'));
      m.mark(label('three'));
      // With only one empty tag in the alphabet, a genuine three-way
      // tie has at least two live letters.
      m.test(a[0], label('a'), label('b'));
      m.mark(label('a')); copy(dest, a); m.go(label('fallback'));
      m.mark(label('b')); copy(dest, b);
      m.mark(label('fallback'));
      if (filler) {
        m.branch(dest[0], () => {}, () => {
          m.set(dest[0], 1); m.set(dest[1], 0); m.set(dest[2], 0);
        });
      }
    });
  }

  function copyOutputScalars() {
    for (const key of ['tau', 'pi', 'cn', 'temp', 'active', 'leftLane', 'rightLane', 'fromLeft', 'fromRight']) {
      m.copy(result[key][0], out[key === 'pi' ? 'address' : key]);
    }
  }

  function emitRepetition() {
    const { strictLeft, strictRight } = core;
    const field = (r, id) => r[id][0];
    const value = (id, n) => m.set(field(result, id), n);
    const assign = (id, r, src = id) => copy(result[id], r[src]);
    const erase = id => clear(result[id]);
    const stencil = record('repetition', ['step', 'size', 'test', 'position', 'flag', 'temporary',
      'leftIn', 'rightIn', 'type', 'cap']);
    const poses = [0, 1, 2].map(i => record('pose.' + i, ['address', 'fifth', 'offset']));
    const [l, c, r] = poses;
    const [lc, cc, rc] = records;
    const type = (dest, src, n) => compareImmediate(dest, src, n);
    const fifth = (src, dst) => {
      m.set(dst.fifth, 6);
      lt(p.test, src.address, g.addrEnd);
      and(p.test, p.test, src.live);
      m.branch(p.test, () => {
        lt(p.test, src.address, g.bias);
        not(p.test, p.test);
        lt(stencil.test, src.address, g.ordinaryEnd);
        and(p.test, p.test, stencil.test);
        m.branch(p.test, () => {
          sub(dst.address, src.address, g.bias);
          divide(dst.address, g.P0, dst.fifth, dst.offset);
        });
      });
    };
    [lc, cc, rc].forEach((src, i) => fifth(src, poses[i]));
    eq(stencil.leftIn, l.fifth, c.fifth);
    and(stencil.leftIn, stencil.leftIn, strictLeft);
    eq(stencil.rightIn, r.fifth, c.fifth);
    and(stencil.rightIn, stencil.rightIn, strictRight);

    function addressed(fifthIndex, apply, otherwise = null) {
      type(p.test, c.fifth, fifthIndex);
      m.branch(p.test, apply, otherwise);
    }

    function onBank(bankType, operate) {
      for (let i = 0; i < 3; i++) {
        type(p.test, out.repeat, i);
        m.branch(p.test, () => operate(bankType + '.' + i));
      }
    }
    function route(step) {
      const { op, route: rs, direction: from } = step;
      const payload = from === 'output' ? 'Y' : 'X';
      const channel = rs.k < 0 ? 'mail.0' : 'mail.1';
      const vLetter = 'validationLetter.1', vBit = 'validationBit.1';
      function overwrite(src) {
        if (from === 'output') onBank('outputs', id => assign(id, center, src));
        else assign('inputs.' + rs.bank, center, src);
      }
      if (op === 'route_local') {
        addressed(rs.dest, () => overwrite(payload));
      } else if (op === 'inject') {
        if (from === 'gather') {
          addressed(rs.source, () => {
            assign(vLetter, center, 'validationLetter.0');
            assign(vBit, center, 'validationBit.0');
          }, () => { erase(vLetter); value(vBit, 1); });
        } else addressed(rs.source, () => assign(channel, center, payload), () => erase(channel));
      } else if (op === 'shift') {
        const upstream = rs.k < 0 ? right : left;
        m.branch(out[rs.k < 0 ? 'gradeRight' : 'gradeLeft'], () => {
          if (from === 'gather') {
            assign(vLetter, upstream); assign(vBit, upstream);
          } else assign(channel, upstream);
        }, () => {
          if (from === 'gather') { erase(vLetter); value(vBit, 1); }
          else erase(channel);
        });
      } else if (op === 'overwrite') {
        addressed(rs.dest, () => {
          if (from === 'gather') {
            assign(rs.source === 1 ? 'inputs.0' : 'inputs.2', center, vLetter);
            if (rs.source === 1) assign('invalid', center, vBit);
          } else overwrite(channel);
        });
      }
    }
    function withinValidation(apply) {

      not(p.test, c.fifth);
      not(p.test, p.test);
      lt(stencil.test, c.fifth, consts.four);
      and(p.test, p.test, stencil.test);
      m.branch(p.test, apply);
    }
    function validate() {
      withinValidation(() => {
        const letter = result['validationLetter.0'], dst = field(result, 'validationBit.0');
        vote([center['inputs.0'], center['inputs.1'], center['inputs.2']], letter);
        add(stencil.position, g.P0, g.P0);
        add(stencil.position, stencil.position, c.offset);
        neutralType(stencil.position, stencil.type);
        // At a represented site the letter's word itself occupies two halves.
        eq(p.test, letter[0], stencil.type);
        not(dst, p.test);
        eq(stencil.test, stencil.type, k.two);
        m.branch(stencil.test, () => {
          lt(p.test, letter[1], k.two);
          not(p.test, p.test);
          or(p.test, p.test, letter[2]);
          m.branch(p.test, () => m.set(dst, 1));
        });
        eq(stencil.test, stencil.type, k.one);
        m.branch(stencil.test, () => {
          or(p.test, letter[1], letter[2]);
          m.branch(p.test, () => m.set(dst, 1));
        });
      });
    }
    function spread(id) {
      const src = field(center, id), dst = field(result, id);
      and(p.test, field(left, id), stencil.leftIn);
      and(stencil.test, field(right, id), stencil.rightIn);
      or(p.test, p.test, stencil.test);
      or(dst, p.test, src);
    }
    function init() {
      value('tape.head', 0);
      addressed(2, () => {
        eq(p.test, c.address, g.u);
        m.branch(p.test, () => value('tape.head', 2));
      });
      value('tape.flags', 0);
      for (let i = 0; i < S; i++) erase('tape.words.' + i);
      erase('Y');
      erase('invalid');
      addressed(2, () => {
        const inputs = [center['inputs.0'], center['validationLetter.0'], center['inputs.2']];
        for (const [i, letter] of inputs.entries()) {
          copy(result['tape.words.' + i], letter.slice(1));
        }
        const flags = field(result, 'tape.flags');
        // The sum has six fixed radices. Emit shift-and-add for each
        // multiplication, with one bit for each source invalid flag.
        const coefficients = [1, 6, 36, 1296, 2592, 5184];
        const sources = [...inputs.map(parts => parts[0]), field(center, 'invalid'),
          field(center, 'validationBit.0'), field(center, 'validationBit.1')];
        sources.forEach((src, i) => {
          m.copy(stencil.temporary, src);
          let coefficient = coefficients[i];
          while (coefficient > 0) {
            if (coefficient % 2 === 1) add(flags, flags, stencil.temporary);
            coefficient = Math.floor(coefficient / 2);
            if (coefficient !== 0) m.word('SHL', stencil.temporary, stencil.temporary);
          }
        });
      });
    }
    function load() {
      addressed(2, () => {
        lt(p.test, c.address, g.u);
        m.branch(p.test, () => {}, () => {
          add(stencil.cap, g.u, consts.three);
          lt(p.test, c.address, stencil.cap);
          m.branch(p.test, () => {
            copy(result['external.0'], [boot.zLo, boot.zHi]);
            erase('external.1'); erase('external.2');
            eq(p.test, c.address, g.u);
            m.branch(p.test, () => {
              promoted.forEach((parts, i) => copy(result['parameter.' + i], parts));
            });
          });
        });
      });
    }
    function shiftLoads() {
      addressed(2, () => {
        eq(stencil.flag, c.address, g.u);
        m.branch(stencil.step, () => {
          m.branch(stencil.flag, () => m.branch(strictRight,
            () => assign('external.2', right, 'external.1'), () => erase('external.2')));
        }, () => {
          add(stencil.cap, g.u, k.one);
          eq(p.test, c.address, stencil.cap);
          or(p.test, p.test, stencil.flag);
          m.branch(p.test, () => m.branch(strictRight,
            () => assign('external.1', right, 'external.0'), () => erase('external.1')));
        });
      });
    }
    function form() {
      erase('Y');
      addressed(2, () => m.branch(field(center, 'invalid'), () => {
        const dest = result.Y;
        m.set(dest[0], 1);
        lt(p.test, c.address, g.start);
        m.branch(p.test, () => {}, () => {
          sub(p.abs, c.address, g.start);
          lt(p.test, p.abs, g.bodyLength);
          m.branch(p.test, () => {
            m.set(stencil.cap, 216);
            divide(field(center, 'tape.flags'), stencil.cap, stencil.temporary, null);
            divide(stencil.temporary, consts.six, null, dest[0]);
            m.branch(dest[0], () => copy(dest.slice(1), center['tape.words.3']));
          });
        });
      }));
    }
    function exec(step) {
      if (step.route) { route(step); return; }
      switch (step.op) {
        case 'empty_output': onBank('outputs', erase); break;
        case 'vote_validate': validate(); break;
        case 'validate_or': withinValidation(() => spread('validationBit.0')); break;
        case 'init_tape': init(); break;
        case 'load': load(); break;
        case 'load_shift': shiftLoads(); break;
        case 'result_flag': addressed(2, () => spread('invalid')); break;
        case 'form_result': form(); break;
        case 'eval':
          emitRepresentedHeadUpdate(m, { core, left, center, right, result, poses, at, capture,
            zeroFifth: 'serialize' });
          break;
        default: throw new Error('unlowered microstep ' + step.op);
      }
    }

    const plan = repetitionPlan(1000n, 123456n).plan;
    m.copy(stencil.step, out.repeatOffset);
    for (const [i, op] of plan.entries()) {
      m.block('transaction-' + op.op, label => {
        if (op.op === 'eval') m.copy(stencil.size, g.evaluatorSteps);
        else if (op.count < 1000n) m.set(stencil.size, Number(op.count));
        else {
          if (op.count % 1000n !== 0n) throw new Error('uncounted symbolic repetition length');
          m.set(stencil.size, 0);
          for (let j = 0n; j < op.count / 1000n; j++) add(stencil.size, stencil.size, g.P0);
        }
        lt(p.test, stencil.step, stencil.size);
        m.test(p.test, label('run'), label('skip'));
        m.mark(label('run'));
        exec(op);
        m.go('serialize');
        m.mark(label('skip'));
        sub(stencil.step, stencil.step, stencil.size);
      });
    }
    m.go('serialize');
  }

  m.mark('compactEntry');
  loadLiterals();
  // The halt test precedes parsing all three inputs. Quotation storage is
  // private work and is regenerated from the source bytes before dispatch.
  promotion();
  copyQuote();
  for (let i = 0; i < 3; i++) parse(i);
  m.go('structuralEntry');

  m.mark('compactResult');
  m.test(out.kind, 'nondead', 'deadStop');
  m.mark('nondead');
  ifCode(out.kind, 1, 'incumbentResult', 'specialResult');
  m.mark('incumbentResult');
  for (const field of shape) copy(result[field.id], center[field.id]);
  copyOutputScalars();
  ifCode(out.op, structuralOps.indexOf('repetition'), 'repetitionResult', 'serialize');
  m.mark('repetitionResult');
  lt(p.test, out.repeatOffset, g.total);
  m.test(p.test, 'repetitionDispatch', 'serialize');
  m.mark('repetitionDispatch');
  emitRepetition();

  m.mark('specialResult');
  for (const field of shape) clear(result[field.id]);
  copyOutputScalars();
  ifCode(out.kind, 4, 'ballotResult', 'birthResult');
  m.mark('ballotResult');
  vote([center['outputs.0'], center['outputs.1'], center['outputs.2']], result.X, true);
  m.go('serialize');
  m.mark('birthResult');
  residue(p.abs, out.address);
  divide(p.abs, g.P0, null, p.end);

  // The central fifth starts at 2*P0.
  add(p.selected, g.P0, g.P0);
  add(p.selected, p.selected, p.end);
  neutralType(p.selected, result.X[0]);
  m.go('serialize');

  m.mark('serialize');
  m.copy(p.ptr, g.start);
  putTag(k.two, k.one);
  for (const field of shape) {
    const parts = result[field.id];
    if (field.type === 'scalar') writeBits(parts[0], widthName[field.size] ?? 1);
    else if (field.type === 'word') writeWord(parts);
    else {
      writeBits(parts[0], 3);
      writeWord(parts.slice(1));
    }
  }
  m.seek(0);
  m.line('SET', { dest: R, immediate: 1 });
  m.line('PUBLISH', { a: R, next: 0 });
  m.mark('deadStop');
  m.seek(0);
  m.line('SET', { dest: R, immediate: 0 });
  m.line('PUBLISH', { a: R, next: 0 });

}

export function compactProgram() { return structuralProgram(emitCompact); }

export function compactGeometry(clock, program, bytes, codec) {
  const bitlength = value => value === 0n ? 0n : BigInt(value.toString(2).length);
  const Q = program.rows.length + 2, F = ISA.flagsDomain;
  const interval = tapeInterval(clock.P0, clock.P);
  const afterPacket = (BigInt(codec.bodyLength) + 1n) / 2n + 1n;
  const afterRegisters = BigInt(program.slots.length);
  const quoteBase = interval.u + (afterPacket > afterRegisters ? afterPacket : afterRegisters);
  const quoteBlocks = BigInt(Math.ceil(program.rows.length / ISA.rowsPerQuoteBlock));
  if (interval.u + 3n >= interval.end || quoteBase + quoteBlocks >= interval.end ||
      interval.start + codec.start < interval.start) throw new RangeError('compact interval cannot hold evaluator');
  const values = {
    ...geometryRegisters(clock), P0: clock.P0, u: interval.u, start: interval.start + codec.start,
    bodyLength: BigInt(codec.bodyLength), addressBits: bitlength(16n * clock.P0 - 1n),
    clockBits: bitlength(clock.T - 1n), headBits: bitlength(BigInt(Q - 1)),
    flagsBits: bitlength(BigInt(F - 1)), counterBits: bitlength(clock.M),
    Q: BigInt(Q), F: BigInt(F), total: clock.total, quoteBytes: BigInt(bytes.length),
    U_initial: BigInt(stateIndex.get(table.initial)), U_halt: BigInt(stateIndex.get(table.halt)),
    w: clock.w, quoteBase, quoteBlocks, evaluatorSteps: clock.evaluatorSteps,
  };
  return { interval, quoteBase, quoteBlocks, values, geometries: ISA.geometryNames.map(name => {
    if (!(name in values)) throw new Error('missing shared geometry ' + name);
    return values[name];
  }) };
}

export function compactEnvironment(clock, width, program = readCompact(), bytes = rowBytes(program.rows), lowerWidth = null) {
  if (width < allowedReadOnlyBits || (lowerWidth !== null && lowerWidth < allowedReadOnlyBits)) {
    throw new RangeError('quotation blocks require word widths of at least ' + allowedReadOnlyBits);
  }
  const codec = packetCodec({ P0: clock.P0, T: clock.T, M: clock.M, Q: program.rows.length + 2,
    F: ISA.flagsDomain, width, K, tapeSlots: S });
  const geometry = compactGeometry(clock, program, bytes, codec);
  const lowerCapacity = 1n << BigInt(lowerWidth ?? width);
  if (geometry.geometries.some(value => value < 0n || value >= lowerCapacity / 16n)) {
    throw new RangeError('geometry scalars need four spare word bits');
  }
  const machine = makeTapeMachine(bytes, width, geometry.interval, lowerWidth, geometry.geometries, UROM);
  return { codec, geometry, machine, listing: program, bytes, tapeSlots: S, startMark: program.entry };
}

function readCompact() {
  return JSON.parse(readFileSync(new URL('./LISTINGS/compact-evaluator.json', import.meta.url)));
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const program = compactProgram(), bytes = rowBytes(program.rows);
  const artifact = new URL('./LISTINGS/compact-evaluator.json', import.meta.url);
  writeFileSync(artifact, JSON.stringify(program, null, 2) + '\n');
  const quote = bytes.toString('hex').match(/.{1,128}/g).join('\n') + '\n';
  writeFileSync(new URL('./LISTINGS/compact-quote.hex', import.meta.url), quote);
  console.log('compact slots=' + program.slots.length + ' rows=' + program.rows.length +
    ' Q=' + (program.rows.length + 2) + ' quote bytes=' + bytes.length +
    ' quote blocks=' + Math.ceil(program.rows.length / ISA.rowsPerQuoteBlock));
}
