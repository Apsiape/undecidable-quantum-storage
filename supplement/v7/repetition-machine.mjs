import { compactTapePatch, ISA } from './typed-tape.mjs';
import { grade, strict, vote } from './native-machine.mjs';

const pad = [1, 0n];
const empty = null;
const zero = 0n;
const bw = 6;
const tag = letter => letter?.[0] ?? 0;
const word = letter => letter?.[1] ?? 0n;
function replace(old, index, value) {
  const copy = old.slice();
  copy[index] = value;
  return copy;
}
function ordinaryFifth(site, P0, P) {
  if (!site || site.pi < 0n || site.pi >= P) return -1;
  return Number(site.pi / P0);
}

export function repetitionPatch([l, c, r], local, env) {
  const { codec, P0, P, startMark = 2, externalWord = zero } = env;
  const { program, repetition } = local;
  if (!program) return {};
  const fifth = ordinaryFifth(c, P0, P);
  const offset = c.pi % P0, u = P / 2n;
  const { op, route, direction } = program;
  const isStrict = (a, b) => strict(a, b, P);
  function lane(bit) { return bit < 0 ? 0 : 1; }
  function fromRoute(rs) {
    if (rs.k > 0 && l && grade(l, c, P) > 0) return l;
    if (rs.k < 0 && r && grade(c, r, P) > 0) return r;
    return null;
  }
  function overwrite(value) {
    if (direction === 'output') return { outputs: replace(c.outputs, repetition, value) };
    return { inputs: replace(c.inputs, route.bank, value) };
  }
  function scratchValidation(value, bit) {
    return { validationLetter: replace(c.validationLetter, 1, value), validationBit: replace(c.validationBit, 1, bit) };
  }
  function sameFifth(a, b) {
    return isStrict(a, b) && ordinaryFifth(a, P0, P) === ordinaryFifth(b, P0, P);
  }

  switch (op) {
    case 'empty_output': return { outputs: replace(c.outputs, repetition, empty) };
    case 'route_local':
      return fifth === route.dest ? overwrite(direction === 'input' ? c.X : c.Y) : {};
    case 'inject':
      if (direction === 'gather') {
        return fifth === route.source ? scratchValidation(c.validationLetter[0], c.validationBit[0]) :
          scratchValidation(empty, 1);
      }
      return { mail: replace(c.mail, lane(route.k), fifth === route.source ?
        direction === 'input' ? c.X : c.Y : empty) };
    case 'shift': {
      const src = fromRoute(route);
      if (direction === 'gather') {
        return scratchValidation(src?.validationLetter[1] ?? empty, src?.validationBit[1] ?? 1);
      }
      return { mail: replace(c.mail, lane(route.k), src?.mail[lane(route.k)] ?? empty) };
    }
    case 'overwrite':
      if (fifth !== route.dest) return {};
      if (direction === 'gather') {
        return route.source === 1
          ? { inputs: replace(c.inputs, 0, c.validationLetter[1]), invalid: c.validationBit[1] }
          : { inputs: replace(c.inputs, 2, c.validationLetter[1]) };
      }
      return overwrite(c.mail[lane(route.k)]);
    case 'vote_validate': {
      if (fifth < 1 || fifth > 3) return {};
      const value = vote(c.inputs);
      return { validationLetter: replace(c.validationLetter, 0, value),
        validationBit: replace(c.validationBit, 0, Number(!codec.valid(offset, value))) };
    }
    case 'validate_or': {
      if (fifth < 1 || fifth > 3) return {};
      const combined = c.validationBit[0] || (sameFifth(l, c) && l.validationBit[0]) ||
        (sameFifth(c, r) && r.validationBit[0]);
      return { validationBit: replace(c.validationBit, 0, Number(combined)) };
    }
    case 'init_tape': {
      const inputs = fifth === 2 ? [c.inputs[0], c.validationLetter[0], c.inputs[2]] : [empty, empty, empty];
      const inputFlags = fifth === 2 ? [c.invalid, c.validationBit[0], c.validationBit[1]] : [0, 0, 0];
      const packedTags = tag(inputs[0]) + bw * tag(inputs[1]) + bw ** 2 * tag(inputs[2]);
      const packedInvalid = inputFlags[0] + 2 * inputFlags[1] + 4 * inputFlags[2];
      return { 'tape.head': c.pi === u ? startMark : 0, 'tape.flags': packedTags + bw ** 4 * packedInvalid,
        'tape.words': [...inputs.map(word), ...Array((env.tapeSlots ?? ISA.slots.length) - 3).fill(zero)], invalid: 0, Y: empty };
    }
    case 'load': {
      if (c.pi < u || c.pi > u + 2n) return {};
      const outcome = { external: [externalWord, zero, zero] };
      if (c.pi === u) outcome.parameter = env.parameterWords.slice();
      return outcome;
    }
    case 'load_shift':
      if (program.offset === 0n && (c.pi === u || c.pi === u + 1n)) {
        return { external: replace(c.external, 1, isStrict(c, r) ? r.external[0] : zero) };
      }
      if (program.offset === 1n && c.pi === u) {
        return { external: replace(c.external, 2, isStrict(c, r) ? r.external[1] : zero) };
      }
      return {};
    case 'eval':
      return compactTapePatch([l, c, r], env.machine);
    case 'result_flag': {
      if (fifth !== 2) return {};
      return { invalid: Number(c.invalid || (sameFifth(l, c) && l.invalid) ||
        (sameFifth(c, r) && r.invalid)) };
    }
    case 'form_result': {
      if (fifth !== 2 || !c.invalid) return { Y: empty };
      if (offset < codec.start || offset >= codec.start + BigInt(codec.bodyLength)) return { Y: pad };
      const code = Math.floor(c['tape.flags'] / (bw ** 3)) % bw;
      return { Y: code ? [code, c['tape.words'][3]] : empty };
    }
    default: throw new Error('unknown repetition operation ' + op);
  }
}

