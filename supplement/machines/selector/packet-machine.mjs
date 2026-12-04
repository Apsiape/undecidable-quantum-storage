import { readFileSync } from 'node:fs';

export const loadListing = name => JSON.parse(readFileSync(
  new URL('./LISTINGS/' + name + '.json', import.meta.url), 'utf8',
));

const source = loadListing('serializer');
const tags = source.packetTags;
const pad = () => [tags.pad, 0n];
const bits = x => x === 0n ? 0 : x.toString(2).length;
const bi = BigInt;

export function packetCodec({ P0, T, M, Q, F, K, width, tapeSlots = 8 }) {
  P0 = bi(P0);
  const P = 5n * P0;
  const sizes = { T: bi(T), '16*P0': 16n * P0, '2': 2n, Q: bi(Q), F: bi(F), 'M+1': bi(M) + 1n };
  const fields = source.fields.map(field => {
    const count = field.repeat === 'K' ? K : field.name === 'tape.words' ? tapeSlots : field.repeat ?? 1;
    const size = sizes[field.size];
    const first = field.first ? -11n * P / 10n : 0n;
    return { ...field, count, size, first, width: field.type === 'scalar' ? bits(size - 1n) :
      field.type === 'word' ? 2 : 5 };
  });
  const bodyLength = 1 + fields.reduce((sum, f) => sum + f.count * f.width, 0);
  if (bi(bodyLength) + 2n > P0) throw new RangeError('packet requires both endpoint pads');
  const start = (P0 - bi(bodyLength)) / 2n;
  const half = 1n << bi(width), mask = half - 1n, endWord = half * half;
  const shape = ['bit'];
  for (const f of fields) {
    for (let k = 0; k < f.count; k++) {
      if (f.type === 'word') shape.push('low', 'high');
      else if (f.type === 'letter') shape.push('bit', 'bit', 'bit', 'low', 'high');
      else shape.push(...Array(f.width).fill('bit'));
    }
  }
  const neutralBody = () => shape.map(type => [type === 'bit' ? tags.bit0 : tags[type], 0n]);

  function valid(offset, letter) {
    if (!Array.isArray(letter) || letter.length !== 2) return false;
    const [tag, word] = letter;
    if (typeof word !== 'bigint' || word < 0n || word >= half) return false;
    if (offset < start || offset >= start + bi(bodyLength)) return tag === tags.pad && word === 0n;
    const type = shape[Number(offset - start)];
    return type === 'bit' ? (tag === tags.bit0 || tag === tags.bit1) && word === 0n : tag === tags[type];
  }

  function packBody(state) {
    const body = neutralBody();
    if (state === null) return body;
    let ptr = 0;
    function putBits(x, n) {
      for (let i = 0; i < n; i++) {
        body[ptr++][0] = (x & 1n) === 1n ? tags.bit1 : tags.bit0;
        x >>= 1n;
      }
    }
    function putWord(x) {
      if (typeof x !== 'bigint' || x < 0n || x >= endWord) throw new RangeError('invalid represented word');
      body[ptr++][1] = x & mask;
      body[ptr++][1] = x >> bi(width);
    }
    putBits(1n, 1);
    for (const f of fields) {
      const values = f.repeat ? state[f.name] : [state[f.name]];
      if (!values || values.length !== f.count) throw new RangeError('invalid field ' + f.name);
      for (const value of values) {
        if (f.type === 'scalar') {
          const x = bi(value) - f.first;
          if (x < 0n || x >= f.size) throw new RangeError('invalid scalar ' + f.name);
          putBits(x, f.width);
        } else if (f.type === 'word') {
          putWord(value);
        } else {
          const tag = value === null ? 0 : value[0];
          if ((value !== null && (!Number.isInteger(tag) || tag < 1 || tag > 5)) ||
              (f.required && value === null)) throw new RangeError('invalid native letter ' + f.name);
          putBits(bi(tag), 3);
          putWord(value === null ? 0n : value[1]);
        }
      }
    }
    return body;
  }

  function allValid(letters, first) {
    for (let i = 0; i < letters.length; i++) {
      if (!valid(first + bi(i), letters[i])) return false;
    }
    return true;
  }

  function unpackBody(body, invalid = false) {
    if (invalid || body.length !== bodyLength ||
        !allValid(body, start)) return { ok: false, value: null };
    let ptr = 0;
    const tag1 = tags.bit1;
    function getBits(n) {
      let x = 0n;
      for (let i = 0; i < n; i++) {
        if (body[ptr++][0] === tag1) x |= 1n << bi(i);
      }
      return x;
    }
    function getWord() {
      const lo = body[ptr++][1];
      return lo | (body[ptr++][1] << bi(width));
    }
    if (getBits(1) === 0n) {
      const canonical = neutralBody();
      return { ok: body.every(([t, v], i) => canonical[i][0] === t && canonical[i][1] === v), value: null };
    }
    const saved = {};
    for (const f of fields) {
      const values = [];
      for (let k = 0; k < f.count; k++) {
        if (f.type === 'scalar') {
          const x = getBits(f.width);
          if (x >= f.size) return { ok: false, value: null };
          const numeric = x + f.first;
          values.push(f.name === 'tau' || f.name === 'pi' || numeric > BigInt(Number.MAX_SAFE_INTEGER)
            ? numeric : Number(numeric));
        } else if (f.type === 'word') {
          values.push(getWord());
        } else {
          const tag = getBits(3), word = getWord();
          if (tag > 5n || (tag === 0n && (word !== 0n || f.required))) return { ok: false, value: null };
          values.push(tag === 0n ? null : [Number(tag), word]);
        }
      }
      saved[f.name] = f.repeat ? values : values[0];
    }
    return { ok: true, value: saved };
  }

  function at(body, i) {
    return i < start || i >= start + bi(bodyLength) ? pad() : body[Number(i - start)].slice();
  }
  function materialize(state, playNeutral = false) {
    if (state === null && !playNeutral) return Array(Number(P0)).fill(null);
    const body = packBody(state);
    return Array.from({ length: Number(P0) }, (_, i) => at(body, bi(i)));
  }
  function parse(packet) {
    if (bi(packet.length) !== P0 || !allValid(packet, 0n)) {
      return { ok: false, value: null };
    }
    return unpackBody(packet.slice(Number(start), Number(start) + bodyLength));
  }
  function defaultState() {
    const state = {};
    for (const f of fields) {
      const value = f.type === 'word' ? 0n : f.type === 'letter' ? (f.required ? pad() : null)
        : f.name === 'tau' || f.name === 'pi' ? 0n : 0;
      state[f.name] = f.repeat ? Array(f.count).fill(value) : value;
    }
    return state;
  }
  return { fields, start, valid, bodyLength, packBody, unpackBody, materialize, parse, at,
    neutralBody, defaultState, half, P0 };
}
