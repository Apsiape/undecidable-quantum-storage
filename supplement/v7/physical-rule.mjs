import { nativeFromListings } from './native-machine.mjs';
import { repetitionPatch } from './repetition-machine.mjs';
import { compileReader } from './receiver-machine.mjs';
import { displayedBit, makeWorkEncoding, plurality, proposePrivateReceiver,
  proposeReference } from './receiver-replicas.mjs';

export function nativeStep(triple, environment) {
  return nativeFromListings(triple, { ...environment, program: repetitionPatch });
}

export function physicalOffsets({ mh, bh, vh, sh, replicaCount = 59n }) {
  [mh, bh, vh, sh, replicaCount] = [mh, bh, vh, sh, replicaCount].map(BigInt);
  const ref = bh + 2n + (2n * vh - 1n), receiver = 18n + 3n * replicaCount;
  const stridePerChannel = ref + sh * receiver;
  const D = 2n + mh * stridePerChannel;
  const referenceBase = channel => 1n + channel * stridePerChannel;
  const receiverBase = (channel, owner) => referenceBase(channel) + ref + owner * receiver;
  function assign(offset) {
    if (offset === 0n) return { kind: 'data' };
    if (offset < 1n || offset >= D - 1n) return null;
    const ordinal = offset - 1n, channel = ordinal / stridePerChannel;
    const rest = ordinal % stridePerChannel;
    if (rest < bh + 2n) return { kind: 'reference-probe', channel };
    if (rest < ref) return { kind: 'reference', channel };
    const privateCell = (rest - ref) % receiver, owner = (rest - ref) / receiver;
    if (privateCell < 18n) return { kind: 'receiver-probe', channel, owner };
    const group = ['wall', 'mode', 'work'][Number((privateCell - 18n) / replicaCount)];
    return { kind: group, channel, owner };
  }
  return { D, r: 2n * D - 1n, mh, bh, vh, sh, replicaCount, assign, referenceBase, receiverBase };
}

const reads = (length, base, fetch) => Array.from({ length: Number(length) },
  (_, i) => fetch(base + BigInt(i)));

// read(physicalPosition, field) accepts "raw" or the symbolic offset of a
// stored field. The read positions include the displacement of the storage
// site from the logical center. The output field uses its translated center.
export function makePhysicalRule(parameters, environment) {
  const offsets = physicalOffsets(parameters);
  const { D, mh, bh, vh, sh, replicaCount, referenceBase, receiverBase, assign } = offsets;
  const table = compileReader(BigInt(parameters.w), BigInt(parameters.n0));
  const work = makeWorkEncoding(table);
  const workOffset = 18n + 2n * replicaCount;

  function old(read, center, offset) { return read(center + offset, offset); }
  function raw(read, center, offset) { return Boolean(read(center + offset, 'raw')); }
  function workReplicas(read, center, channel, owner) {
    return reads(replicaCount, receiverBase(channel, owner) + workOffset, a => old(read, center, a));
  }
  function referenceReplicas(read, center, channel) {
    return reads(2n * vh - 1n, referenceBase(channel) + bh + 2n,
      a => Boolean(old(read, center, a)));
  }
  function receiverTriple(read, center, channel, owner) {
    const base = receiverBase(channel, owner);
    return [-1n, 0n, 1n].map(dx => {
      const x = center + dx * D;
      return {
        wall: reads(replicaCount, base + 18n, a => Boolean(old(read, x, a))),
        mode: reads(replicaCount, base + 18n + replicaCount, a => Boolean(old(read, x, a))),
        work: workReplicas(read, x, channel, owner),
        reference: plurality(referenceReplicas(read, x, channel)),
      };
    });
  }
  function exportWord(read, center) {
    let output = 0n;
    for (let channel = 0n; channel < mh; channel++) {
      let ones = 0n;
      for (let owner = 0n; owner < sh; owner++) {
        ones += BigInt(displayedBit(work, workReplicas(read, center, channel, owner)));
      }
      if (2n * ones > sh) output |= 1n << channel;
    }
    return output;
  }
  function proposeField(read, position, field) {
    if (field === 'raw') return false;
    const role = assign(field);
    if (!role || role.kind.endsWith('-probe')) throw new RangeError('offset without a stored field');
    const center = position - field;
    if (role.kind === 'data') {
      return nativeStep([-1n, 0n, 1n].map(dx => old(read, center + dx * D, 0n)),
        { ...environment, externalWord: exportWord(read, center) });
    }
    const { channel, owner } = role;
    if (role.kind === 'reference') {
      const base = referenceBase(channel);
      return proposeReference(referenceReplicas(read, center, channel),
        reads(bh + 2n, base, a => raw(read, center, a)), Number(bh));
    }
    const base = receiverBase(channel, owner);
    return proposePrivateReceiver(table, work, receiverTriple(read, center, channel, owner), {
      wall: reads(13n, base, a => raw(read, center, a)),
      mode: reads(5n, base + 13n, a => raw(read, center, a)),
    })[role.kind];
  }
  function* fields() {
    yield 'raw';
    yield 0n;
    for (let channel = 0n; channel < mh; channel++) {
      const first = referenceBase(channel) + bh + 2n;
      for (let a = first; a < first + 2n * vh - 1n; a++) yield a;
      for (let owner = 0n; owner < sh; owner++) {
        const start = receiverBase(channel, owner) + 18n;
        for (let a = start; a < start + 3n * replicaCount; a++) yield a;
      }
    }
  }
  return { offsets, work, exportWord, proposeField, fields };
}
