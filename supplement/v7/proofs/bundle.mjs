import { registerHooks } from 'node:module';
import { existsSync, readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
const candidates = process.env.PROOF_SUPPLEMENT
  ? [pathToFileURL(resolve(process.env.PROOF_SUPPLEMENT) + '/')]
  : [new URL('../',import.meta.url)];
export const root=candidates.find(p=>existsSync(new URL('LISTINGS/compact-quote.hex',p)));
if (!root) throw Error('Point PROOF_SUPPLEMENT to the directory containing LISTINGS.');
// Preserve the modules' original URLs so their listing and relative imports
// resolve inside the supplied supplement. Only the two reference sources are
// overlaid; the generator, listings and interpreter ROM come from the archive.
const replacements=new Map(['native-machine','packet-machine'].map(name=>[
  new URL(name+'.mjs',root).href,new URL('reference/'+name+'.mjs',import.meta.url)]));
registerHooks({load(url,context,next) {
  const override=replacements.get(url);
  return override?{format:'module',source:readFileSync(override,'utf8'),shortCircuit:true}:next(url,context);
}});
export const moduleOf = name=>import(new URL(name+'.mjs',root));
