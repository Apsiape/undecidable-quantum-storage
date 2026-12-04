import { proposeReceiver } from './receiver-machine.mjs';

const bi = BigInt;
export function makeWorkEncoding(table) {
  const states = Object.keys(table.rows);
  const ordinal = new Map(states.map((state, i) => [state, i]));
  const cardinality = 16n ** bi(table.tracks.digits.length) * 3n ** 2n *
    2n ** bi(table.tracks.bits.length) * (1n + 2n * bi(states.length));

  function pack(work) {
    const index = work.head === null ? null : ordinal.get(work.head.state);
    if (index === undefined) throw new RangeError('unknown receiver head state');
    let id = index === null ? 0n : 1n + 2n * bi(index) + bi(work.head.slow);
    for (const key of table.tracks.bits) id = 2n * id + bi(work[key]);
    for (const key of ['literal', 'display']) id = 3n * id + bi(work[key] === null ? 0 : work[key] + 1);
    for (const key of table.tracks.digits) id = 16n * id + bi(work.digits[key]);
    if (id < 0n || id >= cardinality) throw new RangeError('illegal receiver work ordinal');
    return id;
  }

  function unpack(id) {
    if (id < 0n || id >= cardinality) throw new RangeError('illegal receiver work ordinal');
    const take = radix => {
      const digit = Number(id % radix);
      id /= radix;
      return digit;
    };
    const work = { digits: {} };
    const digits = table.tracks.digits.slice().reverse();
    for (const key of digits) work.digits[key] = take(16n);
    for (const key of ['display', 'literal']) {
      const ternary = take(3n);
      work[key] = ternary === 0 ? null : ternary - 1;
    }
    for (const key of table.tracks.bits.slice().reverse()) work[key] = take(2n) === 1;
    if (id === 0n) work.head = null;
    else {
      id--;
      const slow = take(2n) === 1;
      work.head = { state: states[Number(id)], slow };
    }
    return work;
  }
  return { cardinality, pack, unpack };
}

export function plurality(group) {
  if (group.length === 0) throw new RangeError('empty replica group');
  const count = new Map();
  for (const value of group) count.set(value, (count.get(value) ?? 0) + 1);
  let best = group[0], max = 0;
  for (const [value, n] of count) {
    if (n > max) { best = value; max = n; }
  }
  return best;
}

export function proposePrivateReceiver(table, encoding, triple, probes) {
  const decoded = triple.map(site => ({
    wall: plurality(site.wall), mode: plurality(site.mode),
    work: encoding.unpack(plurality(site.work)), reference: site.reference,
  }));
  const result = proposeReceiver(table, decoded, decoded[1].reference, probes);
  // One proposal per replica role. The caller distributes this to all 59.
  return { wall: result.wall, mode: result.mode, work: encoding.pack(result.work) };
}

export function proposeReference(old, probes, triggerCount) {
  const a = probes[triggerCount], b = probes[triggerCount + 1];
  if (a !== b && probes.slice(0, triggerCount).every(Boolean)) return a;
  return plurality(old);
}
export const displayedBit = (encoding, workReplicas) => encoding.unpack(plurality(workReplicas)).display ?? 0;
