import {lane,program,rom,U,contracts} from './audit.mjs';
import {suite} from './whole.mjs';
export const trials=await suite(lane,program,rom,U);
console.log(lane,trials.cases.length,'initialized executions;',trials.positive.size,'different executed PCs.');
