import { ISA } from './typed-tape.mjs';

const A = 4, B = 5, R = 6, D = 7;

export function emitRepresentedHeadUpdate(m, c) {
  const { core, left, center, right, result, poses, zeroFifth, at, capture } = c;
  const { geometry: g, consts: k, strictLeft, strictRight, add, sub, eq, gt, lt, or, and, not, divide } = core;
  const slot = name => m.slot('dispatch.' + name);
  const rec = (name, fields) => m.record('dispatch.' + name, fields);
  const f = rec('decode', ['pc', 'offset', 'block', 'shift', 'word', 'op', 'move', 'dest', 'sourceA',
    'sourceB', 'alu', 'immediate', 'next', 'zero', 'mask8', 'mask16', 'mask32', 'blockRows',
    'temp', 'test', 'constant', 'selector', 'pos', 'tiny', 'aLo', 'aHi', 'bLo', 'bHi',
    'vLo', 'vHi', 'carry', 'seam', 'pieces', 'ready', 'fWidth']);
  const x = [f.aLo, f.aHi], y = [f.bLo, f.bHi], v = [f.vLo, f.vHi];
  const copy = (to, from) => to.forEach((reg, i) => m.copy(reg, from[i]));
  const clear = a => a.forEach(reg => m.set(reg, 0));
  function is(dst, src, value) {
    m.set(f.constant, value);
    eq(dst, src, f.constant);
  }
  function dispatch(selector, actions, fail, stem) {
    m.block(stem, label => {
      actions.forEach((action, i) => {
        if (!action) return;
        is(f.test, selector, i);
        m.test(f.test, label('case' + i), label('next' + i));
        m.mark(label('case' + i));
        action();
        m.go(label('end'));
        m.mark(label('next' + i));
      });
      if (fail) m.go(fail);
      m.mark(label('end'));
    });
  }
  function constMask(target, count) {
    m.set(target, count === 8 ? 255 : 65535);
    if (count === 32) {
      m.copy(f.tiny, target);
      for (let i = 0; i < 16; i++) m.word('SHL', target, target);
      or(target, target, f.tiny);
    }
  }
  function decode(pc) {
    // The quotation in work cells is the fresh copy reconstructed during
    // the preamble. Fixed row encoding and domain checks apply at assembly.
    sub(f.pc, pc, k.two);
    divide(f.pc, f.blockRows, f.block, f.offset);
    add(f.block, f.block, g.quoteBase);
    at(f.block);
    m.line('WORD', { alu: 'COPY', dest: R, a: D });
    capture(f.word, R);
    m.copy(f.shift, f.offset);
    for (let i = 0; i < 7; i++) m.word('SHL', f.shift, f.shift);

    // Trim earlier rows while holding the block and shift count in the head.
    m.seek(f.word);
    m.line('WORD', { alu: 'COPY', dest: A, a: D });
    m.seek(f.shift);
    m.line('WORD', { alu: 'COPY', dest: B, a: D });
    m.line('SET', { dest: R, immediate: 0 });
    m.line('WORD', { alu: 'NOT', dest: R, a: R });
    m.block('quote-row-shift', label => {
      m.mark(label('top'));
      m.line('TEST', { a: B, next: label('shift'), zero: label('done') });
      m.mark(label('shift'));
      m.line('WORD', { alu: 'SHR', dest: A, a: A });
      m.line('WORD', { alu: 'ADD', dest: B, a: B, b: R, next: label('top') });
      m.mark(label('done'));
    });
    const columns = [[f.op, 8], [f.move, 8], [f.dest, 8], [f.sourceA, 8], [f.sourceB, 8],
      [f.alu, 8], [f.immediate, 16], [f.next, 32], [f.zero, 32]];
    columns.forEach(([target, bits], i) => {
      const mask = bits === 8 ? f.mask8 : bits === 16 ? f.mask16 : f.mask32;
      m.seek(mask);
      m.line('WORD', { alu: 'COPY', dest: B, a: D });
      m.line('WORD', { alu: 'AND', dest: R, a: A, b: B });
      capture(target, R);
      if (i !== columns.length - 1) for (let j = 0; j < bits; j++) {
        m.line('WORD', { alu: 'SHR', dest: A, a: A });
      }
    });
  }

  function loadWord(selector, words, pair, fail) {
    dispatch(selector, words.map(parts => () => copy(pair, parts)), fail, 'load-word-selector');
  }

  function applyALU(label) {
    const actions = {
      COPY: () => copy(v, x),
      AND: () => v.forEach((reg, i) => and(reg, x[i], y[i])),
      OR: () => v.forEach((reg, i) => or(reg, x[i], y[i])),
      XOR: () => v.forEach((reg, i) => m.word('XOR', reg, x[i], y[i])),
      NOT: () => v.forEach((reg, i) => m.word('NOT', reg, x[i])),
      ADD: () => {
        add(v[0], x[0], y[0]);
        lt(f.carry, v[0], x[0]);
        add(v[1], x[1], y[1]);
        add(v[1], v[1], f.carry);
      },
      SHL: () => {
        m.word('SHL', v[0], x[0]);
        m.word('SHR', f.temp, v[0]);
        lt(f.carry, f.temp, x[0]);
        m.word('SHL', v[1], x[1]);
        or(v[1], v[1], f.carry);
      },
      SHR: () => {
        m.word('SHR', v[0], x[0]);
        m.word('SHR', v[1], x[1]);
        and(f.carry, x[1], k.one);
        m.branch(f.carry, () => or(v[0], v[0], f.seam));
      },
      EQ: () => {
        eq(v[0], x[0], y[0]);
        eq(f.carry, x[1], y[1]);
        and(v[0], v[0], f.carry);
        m.set(v[1], 0);
      },
      LT: () => {
        eq(f.carry, x[1], y[1]);
        m.branch(f.carry, () => lt(v[0], x[0], y[0]), () => lt(v[0], x[1], y[1]));
        m.set(v[1], 0);
      },
      ZERO: () => {
        or(f.temp, x[0], x[1]);
        not(v[0], f.temp);
        m.set(v[1], 0);
      },
      POPCOUNT: () => {
        m.word('POPCOUNT', v[0], x[0]);
        m.word('POPCOUNT', f.carry, x[1]);
        add(v[0], v[0], f.carry);
        m.set(v[1], 0);
      },
    };
    dispatch(f.alu, ISA.alu.map(name => actions[name]), label, 'alu-dispatch');
  }
  const wordsOf = state => ISA.slots.map((_, i) => state['tape.words.' + i]);
  const operands = state => [...[0, 1, 2].map(i => state['external.' + i]),
    ...Array.from({ length: 9 }, (_, i) => state['parameter.' + i])];
  const field = (b, name) => b[name][0];

  function image(prefix) {
    const words = ISA.slots.map((_, i) => [slot(prefix + '.word.' + i + '.lo'), slot(prefix + '.word.' + i + '.hi')]);
    return {
      words, ...rec(prefix, ['head', 'move', 'flags', 'invalid']),
    };
  }
  const images = [image('left'), image('center'), image('right')];

  function localMove(out, p, targetLo, targetHi) {
    m.block('tape-seek', label => {
      m.test(targetHi, label('right'), label('compare'));
      m.mark(label('compare'));
      eq(f.test, p, targetLo);
      m.test(f.test, label('end'), label('unequal'));
      m.mark(label('unequal'));
      lt(f.test, p, targetLo);
      m.test(f.test, label('right'), label('left'));
      m.mark(label('right'));
      m.set(out.move, 2);
      m.go(label('again'));
      m.mark(label('left'));
      m.set(out.move, 1);
      m.mark(label('again'));
      m.copy(out.head, f.ready);
      m.mark(label('end'));
    });
  }

  function publishBool(out) {
    or(f.temp, x[0], x[1]);
    not(f.temp, f.temp);
    not(out.invalid, f.temp);
  }

  function unpackTag(dest, flags, selector, fail) {
    dispatch(selector, Array.from({ length: 7 }, (_, i) => () => {
      m.set(f.pieces, i < 4 ? 6 ** i : 6 ** 4 * 2 ** (i - 4));
      divide(flags, f.pieces, f.tiny, null);
      m.set(f.pieces, i < 4 ? 6 : 2);
      divide(f.tiny, f.pieces, null, dest);
    }), fail, 'unpack-tag');
  }

  function execute(state, loc, fifth, out, isCenter) {
    m.block('old-head-intent', label => {
      m.set(out.head, 0);
      m.set(out.move, 0);
      const flags = field(state, 'tape.flags'), pc = field(state, 'tape.head');
      m.copy(out.flags, flags);
      m.copy(out.invalid, field(state, 'invalid'));
      const words = wordsOf(state);
      words.forEach((word, i) => copy(out.words[i], word));
      eq(f.test, fifth, k.two);
      m.test(f.test, label('inside'), label('end'));
      m.mark(label('inside'));
      m.test(pc, label('haveHead'), label('end'));
      m.mark(label('haveHead'));
      eq(f.test, pc, k.one);
      m.test(f.test, label('reject'), label('decode'));
      m.mark(label('decode'));
      m.copy(f.ready, pc);
      decode(pc);
      m.copy(out.head, f.next);
      m.copy(out.move, f.move);

      const store = () => m.go(label('store'));
      const lhs = () => loadWord(f.sourceA, words, x, label('reject'));
      const rhs = () => loadWord(f.sourceB, words, y, label('reject'));
      const oneWord = (op, register, immediate = 0) => {
        m.seek(register);
        m.line(op, { dest: R, a: D, ...(op === 'U_TABLE' ? { immediate } : {}) });
        capture(v[0], R);
      };
      const actions = {
        PASS: () => {},
        SET: () => { m.copy(v[0], f.immediate); m.set(v[1], 0); store(); },
        WORD: () => { lhs(); rhs(); applyALU(label('reject')); store(); },
        TEST: () => { lhs(); or(f.temp, x[0], x[1]); m.branch(f.temp, () => {}, () => m.copy(out.head, f.zero)); },
        FLAGS: () => m.copy(out.flags, f.immediate),
        SEEK: () => {
          add(f.pos, g.u, f.immediate);
          localMove(out, loc, f.pos, k.zero);
        },
        SEEK_WORD: () => { lhs(); localMove(out, loc, ...x); },
        PUBLISH: () => { lhs(); publishBool(out); },
        LATCH: () => { loadWord(f.immediate, operands(state), v, label('reject')); store(); },
        GEOMETRY: () => {
          dispatch(f.immediate, ISA.geometryNames.map(name => () => m.copy(v[0], g[name])),
            label('reject'), 'geometry-selector');
          m.set(v[1], 0);
          store();
        },
        QUOTE: () => {
          lhs();
          clear(v);
          m.branch(x[1], () => {}, () => oneWord('QUOTE', x[0]));
          store();
        },
        TAG: () => { unpackTag(v[0], flags, f.immediate, label('reject')); m.set(v[1], 0); store(); },
        TAG_OUT: () => {
          lhs();
          m.set(f.pieces, 6);
          lt(f.test, x[0], f.pieces);
          not(f.temp, x[1]);
          and(f.test, f.test, f.temp);
          m.test(f.test, label('validResultTag'), label('reject'));
          m.mark(label('validResultTag'));
          m.set(f.pieces, 216);
          divide(flags, f.pieces, f.tiny, null);
          m.set(f.pieces, 6);
          divide(f.tiny, f.pieces, null, f.pieces);
          sub(f.pieces, x[0], f.pieces);
          // Signed change times 216 uses modular addition with the exact
          // constant shift decomposition 216 = 128+64+16+8.
          m.copy(f.tiny, f.pieces);
          for (let i = 1; i <= 7; i++) {
            m.word('SHL', f.tiny, f.tiny);
            if ([3, 4, 6, 7].includes(i)) add(out.flags, out.flags, f.tiny);
          }
        },
        U_TABLE: () => {
          lhs();
          clear(v);
          m.branch(x[1], () => {}, () => dispatch(f.immediate,
            [0, 1, 2].map(i => () => oneWord('U_TABLE', x[0], i)), label('reject'), 'u-column'));
          store();
        },
      };
      dispatch(f.op, ISA.opcodes.map(name => actions[name]), label('reject'),
        isCenter ? 'center-opcode' : 'neighbor-opcode');
      m.go(label('end'));
      m.mark(label('store'));
      dispatch(f.dest, out.words.map(parts => () => copy(parts, v)), label('reject'), 'store-word-selector');
      m.go(label('end'));
      m.mark(label('reject'));
      m.set(out.head, 1);
      m.set(out.move, 0);
      m.mark(label('end'));
    });
  }

  constMask(f.mask8, 8);
  constMask(f.mask16, 16);
  constMask(f.mask32, 32);
  m.set(f.blockRows, ISA.rowsPerQuoteBlock);
  m.word('NOT', f.temp, k.zero);
  m.word('SHR', f.seam, f.temp);
  m.word('XOR', f.seam, f.temp, f.seam);
  const triples = [left, center, right];
  for (let i = 0; i < 3; i++) execute(triples[i], poses[i].address, poses[i].fifth, images[i], i === 1);
  const [l, active, r] = images;
  m.block('move-conflict', label => {
    const resultHead = result['tape.head'][0];
    const resultWords = wordsOf(result);
    m.set(resultHead, 0);
    eq(f.test, poses[1].fifth, k.two);
    m.test(f.test, label('inside'), zeroFifth);
    m.mark(label('inside'));
    resultWords.forEach((parts, i) => copy(parts, active.words[i]));
    m.copy(result['tape.flags'][0], active.flags);
    m.copy(result.invalid[0], active.invalid);
    not(f.test, active.move);
    m.test(f.test, label('testOwnHead'), label('checkLeft'));
    m.mark(label('testOwnHead'));
    m.test(active.head, label('useOwn'), label('checkLeft'));
    m.mark(label('useOwn'));
    m.copy(resultHead, active.head);
    m.go(label('end'));
    m.mark(label('checkLeft'));
    eq(f.test, l.move, k.two);
    and(f.test, f.test, strictLeft);
    m.test(f.test, label('leftNonzero'), label('checkRight'));
    m.mark(label('leftNonzero'));
    m.test(l.head, label('takeLeft'), label('checkRight'));
    m.mark(label('takeLeft'));
    m.copy(resultHead, l.head);
    for (const i of ISA.movingSlots) copy(resultWords[i], l.words[i]);
    m.go(label('end'));
    m.mark(label('checkRight'));
    eq(f.test, r.move, k.one);
    and(f.test, f.test, strictRight);
    m.test(f.test, label('rightNonzero'), label('end'));
    m.mark(label('rightNonzero'));
    m.test(r.head, label('takeRight'), label('end'));
    m.mark(label('takeRight'));
    m.copy(resultHead, r.head);
    for (const i of ISA.movingSlots) copy(resultWords[i], r.words[i]);
    m.mark(label('end'));
  });
}
