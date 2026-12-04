const bi = BigInt;
function bitCount(x) {
  let c = 0n;
  while (x !== 0n) { x &= x - 1n; c++; }
  return c;
}

export function halfALU(halfWidth) {
  if (!Number.isInteger(halfWidth) || halfWidth < 4) throw new RangeError('halfWidth >= 4 required');
  const h = bi(halfWidth), max = (1n << h) - 1n;
  const x0 = 0n, flag = b => [bi(b), x0];
  const parts = x => [x & max, x >> h];
  const join = ([lo, hi]) => lo | (hi << h);
  function op(code, [a, A], [b, B] = [x0, x0]) {
    switch (code) {
      case 'COPY': return [a, A];
      case 'AND': return [a & b, A & B];
      case 'OR': return [a | b, A | B];
      case 'XOR': return [a ^ b, A ^ B];
      case 'NOT': return [a ^ max, A ^ max];
      case 'ADD': {
        const lo = (a + b) & max;
        return [lo, (A + B + bi(lo < a)) & max];
      }
      case 'SHL': return [(a << 1n) & max, ((A << 1n) & max) | (a >> (h - 1n))];
      case 'SHR': return [(a >> 1n) | ((A & 1n) << (h - 1n)), A >> 1n];
      case 'EQ': return flag(a === b && A === B);
      case 'LT': return flag(A < B || (A === B && a < b));
      case 'ZERO': return flag(a === x0 && A === x0);
      case 'POPCOUNT': return [bitCount(a) + bitCount(A), x0];
      default: throw new Error('unknown word opcode ' + code);
    }
  }
  return { parts, join, op, max };
}

// The true read-only parameter enters here. A provided table is a finite U
// transition map. Mutable packet fields never supply this parameter.
export function promote(literal, external, halfWidth, U) {
  const alu = halfALU(halfWidth);
  const run = (op, x, y) => alu.join(alu.op(op, alu.parts(x), y === undefined ? undefined : alu.parts(y)));
  if (literal.mode === 'halted') return { lambda: structuredClone(literal), z: 0n };
  if (literal.mode === 'SEARCH') {
    const [z0, z1, z2] = external;
    const flips = run('AND', run('XOR', z0, z1), run('XOR', z1, z2));
    if (run('LT', literal.threshold, run('POPCOUNT', flips))) {
      const planes = Object.fromEntries(U.symbols.map(letter => [letter, 0n]));
      planes[U.input] = literal.mu;
      return { lambda: { mode: 'LOCKED', state: U.initial, head: 1n, planes }, z: 0n };
    }
    return { lambda: { ...literal, mu: run('OR', literal.mu, run('ADD', literal.mu, 1n)) }, z: z0 };
  }
  if (literal.mode !== 'LOCKED') throw new Error('invalid read-only parameter mode');
  const { head, planes, state } = literal;
  const seen = U.symbols.find(letter => !run('ZERO', run('AND', planes[letter] ?? 0n, head))) ?? '_';
  const [next, write, move] = U.rows[state]?.[seen] ?? [];
  if (next === undefined) throw new Error('missing U row for ' + state + '/' + seen);
  const written = Object.fromEntries(U.symbols.map(letter => {
    const cleared = run('AND', planes[letter] ?? 0n, run('NOT', head));
    return [letter, letter === write ? run('OR', cleared, head) : cleared];
  }));
  let headNext = head;
  if (move === 1) headNext = run('SHL', head);
  if (move === -1 && head !== 1n) headNext = run('SHR', head);
  return { lambda: { mode: next === U.halt ? 'halted' : 'LOCKED',
    state: next, head: headNext, planes: written }, z: 0n };
}
export function evaluateBoundary({ literal, external, width, U, codec, packets, native }) {
  const { lambda, z } = promote(literal, external, width, U);
  if (lambda.mode === 'halted') return null;
  return native(packets.map(packet => codec.parse(packet).value), lambda, z);
}
