import { compactEnvironment } from './compact-evaluator.mjs';
import { nativeFromListings } from './native-machine.mjs';
import { repetitionPatch } from './repetition-machine.mjs';
import { encodeUniversalLatches, loadUniversalTable } from './universal-machine.mjs';

export function structuralRule(clock, width) {
  const table = loadUniversalTable();
  const literal = { mode: 'LOCKED', head: 1n, state: table.initial, planes: { [table.input]: 1n } };
  const environment = { ...clock, ...compactEnvironment(clock, width), mode: 'LOCKED', externalWord: 0n,
    parameterWords: encodeUniversalLatches(literal, table), program: repetitionPatch };
  return { environment, literal, step: triple => nativeFromListings(triple, environment) };
}
