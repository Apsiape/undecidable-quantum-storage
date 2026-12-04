// Run one proof script and keep its complete transcript (stdout and stderr) in a file.
// Usage: node tee.mjs <transcript> <script.mjs> [arguments...]
// The transcript is written by this program when the process exits; the exit code is kept.
import { mkdirSync, writeFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
const [log, script, ...args] = process.argv.slice(2);
if (!log || !script) throw Error('usage: node tee.mjs <transcript> <script.mjs> [arguments...]');
const chunks = [];
for (const stream of [process.stdout, process.stderr]) {
  const write = stream.write.bind(stream);
  stream.write = (chunk, ...rest) => {
    chunks.push(typeof chunk === 'string' ? chunk : Buffer.from(chunk).toString('utf8'));
    return write(chunk, ...rest);
  };
}
process.argv = [process.argv[0], resolve(script), ...args];
process.on('exit', code => {
  chunks.push('[exit code ' + code + ']\n');
  mkdirSync(dirname(resolve(log)), { recursive: true });
  writeFileSync(resolve(log), chunks.join(''));
});
try {
  await import(pathToFileURL(resolve(script)).href);
} catch (error) {
  console.error(error);
  process.exitCode = 1;
}
