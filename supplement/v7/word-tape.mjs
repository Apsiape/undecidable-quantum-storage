// Finite row interpreter for the proposed native word tape. The register
// indices 4,5,6 are the moving a,b,r payload, also legal on a headless cell.
const ALU_CODES = new Set([
  'COPY', 'AND', 'OR', 'XOR', 'NOT', 'ADD', 'SHL', 'SHR', 'EQ', 'LT', 'ZERO', 'POPCOUNT',
]);
const NO_HEAD = 0, REJECT = 1;

export function proposeTapeHead(triple, clock, program, wordOp, inside) {
  const [l, c, r] = triple;
  if (!c) return {};
  function issue(site) {
    if (site === null || site['tape.head'] === NO_HEAD || !inside(site)) return null;
    const pc = site['tape.head'], incoming = site['tape.words'], flags = site['tape.flags'];
    const line = Object.hasOwn(program, pc) ? program[pc] : null;
    const link = (state, move, words, nextFlags = flags) => ({ state, move, words, flags: nextFlags });
    const bad = () => link(REJECT, 0, incoming);
    if (pc === REJECT) return bad();
    if (!line || ![-1, 0, 1].includes(line.move) ||
        !Number.isInteger(line.next) || line.next < 0) return bad();
    switch (line.op) {
      case 'pass':
        return link(line.next, line.move, incoming);
      case 'branch':
        if (!Number.isInteger(line.test) || line.test < 0 || line.test >= incoming.length ||
            !Number.isInteger(line.no) || line.no < 0) return bad();
        return link(incoming[line.test] !== 0n ? line.next : line.no, line.move, incoming);
      case 'flags':
        return Number.isInteger(line.value) && line.value >= 0 ? link(line.next, line.move, incoming, line.value) : bad();
      case 'word': {
        if (!ALU_CODES.has(line.code) || ![line.dest, line.a, line.b].every(i =>
          Number.isInteger(i) && i >= 0 && i < incoming.length)) return bad();
        const words = incoming.slice();
        words[line.dest] = wordOp(line.code, incoming[line.a], incoming[line.b]);
        return link(line.next, line.move, words);
      }
      default: return bad();
    }
  }

  const own = issue(c);
  if (!inside(c)) return { 'tape.head': NO_HEAD };
  const left = l && l.tau === c.tau && l.pi + 1n === c.pi && c.pi < clock.P ? issue(l) : null;
  const right = r && r.tau === c.tau && c.pi + 1n === r.pi && r.pi < clock.P ? issue(r) : null;
  const winner = [own?.move === 0 ? own : null, left?.move === 1 ? left : null,
    right?.move === -1 ? right : null].find(entry => entry && entry.state !== NO_HEAD);
  const words = (own?.words ?? c['tape.words']).slice();
  if (winner) words.splice(4, 3, ...winner.words.slice(4, 7));
  return { 'tape.head': winner?.state ?? NO_HEAD, 'tape.words': words, 'tape.flags': own?.flags ?? c['tape.flags'] };
}

