// Extract the 475 PC-labelled operations of the structural kernel from the certificate transcript
// (audit.mjs --core) into results/kernel-listing.txt.
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
const text = readFileSync(new URL('./results/certificate.txt', import.meta.url), 'utf8');
const ops = text.split(/\r?\n/).filter(line => /^\s*\d+\.\.\d+\s+/.test(line));
assert.equal(ops.length, 475, 'expected 475 listing lines');
writeFileSync(new URL('./results/kernel-listing.txt', import.meta.url), ops.join('\n') + '\n');
console.log('Wrote results/kernel-listing.txt: ' + ops.length + ' operations.');
