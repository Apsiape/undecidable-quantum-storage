import { makePhysicalRule, physicalOffsets } from '../physical-rule.mjs';
import { compactEnvironment } from './compact-evaluator.mjs';
import { encodeUniversalLatches, loadUniversalTable } from './v-machine.mjs';

// The same clock envelope holds for each admissible structural width.
// P < T and 4T <= P^2 give the two least exponents below.
export const dMoment = 5n, geometryRatio = 2n, degree = 10000n;
const max = (a,b) => a > b ? a : b;
function admission(rho) {
  const D = 2n * dMoment * rho + 20n;
  const M = max(2n * rho + 2n * (degree + 1n) * D + 20n,
                2n * (dMoment + 1n) * rho + 20n);
  return { rho, D, M };
}
export const short = admission(18n * geometryRatio + 2n);
const bh = max(21n, short.M + 20n), vh = short.M + 20n, sh = 4n * short.M + 85n;
export const long = admission((bh + 7n) * geometryRatio + 2n);
const mh = 20n * (long.M + 20n) + 1n;
export const prefix = 2n * (bh + 6n) + 5n, redundancy = prefix + long.M + 5n;
export const parameters = { w: 10000000000n, bh, vh, sh, mh, replicaCount: 59n, n0: 1000000n };
export const baseWidth = max(max(8192n, 2n * parameters.w + 8n), mh + 4n);
export const offsets = physicalOffsets(parameters);
export function selectorRule(clock, width, roles = parameters) {
  const table = loadUniversalTable();
  const environment = compactEnvironment(clock, width);
  const parameterWords = encodeUniversalLatches({ mode: 'SEARCH', threshold: roles.mh / 2n }, table);
  return makePhysicalRule(roles, { ...clock, ...environment, mode: 'SEARCH', parameterWords });
}
