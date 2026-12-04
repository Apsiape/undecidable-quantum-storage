import assert from 'node:assert/strict';
import { blankCell } from './receiver-machine.mjs';
import { makePhysicalRule, physicalOffsets } from './physical-rule.mjs';

const parameters = { bh: 2n, vh: 2n, sh: 3n, mh: 3n, replicaCount: 3n, w: 9n, n0: 2n };
const rule = makePhysicalRule(parameters, { mode: 'halted' });
const { offsets, work, proposeField } = rule;
const { r, referenceBase, receiverBase } = offsets;
const fields = Array.from(rule.fields());
assert.equal(BigInt(fields.length), 2n + parameters.mh * (2n * parameters.vh - 1n +
  parameters.sh * 3n * parameters.replicaCount));
assert.equal(fields.length, new Set(fields).size);
assert.equal(work.cardinality > 0n, true);
const baseline = work.pack(blankCell());
const translation = 149n, center = 300n;
const referenceProbes = new Set([0n, 1n, 2n].map(a => center + referenceBase(0n) + a));
const ownerZeroWall = receiverBase(0n, 0n) + 18n;
const activeWall = new Set(Array.from({ length: 3 }, (_, i) => center + ownerZeroWall + BigInt(i)));
let origin = center, seen = 0;
function read(x, field) {
  assert.ok(origin - r <= x && x <= origin + r, 'outside radius');
  seen++;
  if (field === 'raw') return referenceProbes.has(x);
  const role = offsets.assign(field);
  if (field === 0n) return null;
  if (role.kind === 'work') return baseline;
  return activeWall.has(x) && role.kind === 'wall';
}
assert.equal(proposeField(read, center, 'raw'), false);
const referenceBit = referenceBase(0n) + parameters.bh + 2n;
origin = center + referenceBit;
assert.equal(proposeField(read, origin, referenceBit), true);
origin = center + ownerZeroWall;
assert.equal(proposeField(read, origin, ownerZeroWall), true);
assert.equal(proposeField((x, f) => read(x - translation, f), origin + translation, ownerZeroWall), true);
origin = center;
assert.equal(proposeField(read, origin, 0n), null);
assert.ok(seen > 0);
console.log('physical offset/field enumeration, shifted proposals and radius checks passed');
