// Lowering of the receiver source (LISTINGS/receiver.json) into the compiled table at w = 10^10,
// n_0 = 10^6 (LISTINGS/receiver.rows.json): the number of listed states, the number of expanded
// instruction sites, and the expanded-site total of every source line, compared with the count
// table of RECEIVER-AND-LAYOUT.md. Usage, from this directory: node receiver-check.mjs
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {root} from './bundle.mjs';
import {verifyLowering} from './receiver-lowering.mjs';
const flagship=JSON.parse(readFileSync(new URL('LISTINGS/receiver.rows.json',root)));
const source=JSON.parse(readFileSync(new URL('LISTINGS/receiver.json',root)));
const graph=verifyLowering(source,flagship);
const proof=readFileSync(new URL('RECEIVER-AND-LAYOUT.md',import.meta.url),'utf8');
let covered=0;
for(const [,a,end,n] of proof.matchAll(/^\| (\d+)(?:–(\d+))?, [^|]+\| (\d+) \|/gm)) {
 assert.equal(Number(a),covered+1);
 let total=0;for(let i=Number(a);i<=Number(end??a);i++)total+=graph.totals.get(i);
 assert.equal(total,Number(n),'count table '+a);covered=Number(end??a);
}
assert.equal(covered,110);
console.log('Receiver lowering: '+graph.states+' listed states, '+graph.sites+' expanded sites; all 110 source lines in the count table.');
