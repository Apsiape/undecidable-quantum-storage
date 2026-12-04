import { loadListing } from './packet-machine.mjs';
import { repetitionPatch } from './repetition-machine.mjs';
const control = loadListing('control'), verifier = loadListing('verifier'), repeat = loadListing('repetition');
const bi = BigInt;
const mod = (x, y) => ((x % y) + y) % y;

export function letterEqual(left, right) {
  return left === null || right === null ? left === right : left[0] === right[0] && left[1] === right[1];
}
export function vote([a, b, c]) {
  if (letterEqual(a, b) || letterEqual(a, c)) return a;
  if (letterEqual(b, c)) return b;
  const live = [a, b, c].filter(letter => letter !== null);
  return live.length >= 2 ? live[0] : null;
}

function evalExpr(expr, bindings) {
  if (typeof expr === 'string' && expr.startsWith('$')) {
    return expr.slice(1).split('.').reduce((object, key) => object?.[key], bindings);
  }
  if (Array.isArray(expr)) {
    const [op, ...args] = expr;
    if (op === 'and') return args.every(x => evalExpr(x, bindings));
    if (op === 'or') return args.some(x => evalExpr(x, bindings));
    if (op === 'if') return evalExpr(args[evalExpr(args[0], bindings) ? 1 : 2], bindings);
    const v = args.map(x => evalExpr(x, bindings));
    const equal = (x, y) =>
      (typeof x === 'number' && typeof y === 'bigint') || (typeof x === 'bigint' && typeof y === 'number')
        ? bi(x) === bi(y) : x === y;
    switch (op) {
      case 'eq': return equal(v[0], v[1]);
      case 'ne': return !equal(v[0], v[1]);
      case 'lt': return v[0] < v[1];
      case 'gt': return v[0] > v[1];
      case 'ge': return v[0] >= v[1];
      case 'add': return v.reduce((x, y) => x + bi(y), 0n);
      case 'sub': return bi(v[0]) - bi(v[1]);
      case 'mul': return v.reduce((x, y) => x * bi(y), 1n);
      case 'mod': return mod(bi(v[0]), bi(v[1]));
      case 'min': return v[0] < v[1] ? v[0] : v[1];
      default: throw new Error('unknown guard op ' + op);
    }
  }
  if (expr && typeof expr === 'object') {
    return Object.fromEntries(Object.entries(expr).map(([k, x]) => [k, evalExpr(x, bindings)]));
  }
  return expr;
}
function commands(list, routine, bindings) {
  for (const [guard, action] of list.routines[routine]) {
    if (evalExpr(guard, bindings)) return evalExpr(action, bindings);
  }
  throw new Error('uncovered case in ' + routine);
}
export function grade(left, right, P) {
  return commands(control, 'grade', { left, right, P });
}
export function strict(left, right, P) {
  return commands(verifier, 'strict', { left, right, P });
}

export function repetitionPlan(P0, evaluatorSteps) {
  const routes = (all, direction) => all.flatMap(route => route.k === 0
    ? [{ op: 'route_local', direction, route, count: 1n }]
    : [{ op: 'inject', direction, route, count: 1n },
      { op: 'shift', direction, route, count: bi(Math.abs(route.k)) * P0 },
      { op: 'overwrite', direction, route, count: 1n }]);
  const plan = repeat.instructions.flatMap(step => {
    if (step.op === 'input_routes') return routes(repeat.inputRoutes, 'input');
    if (step.op === 'output_routes') return routes(repeat.outputRoutes, 'output');
    if (step.op === 'gather_route') return routes([{
      source: step.source, dest: step.dest, k: step.k, lane: step.lane,
    }], 'gather');
    if (step.op === 'idle_remainder') return [];
    const count = step.repeat === 'P0' ? P0 : step.repeat === 'w^64' ? evaluatorSteps : bi(step.repeat ?? 1);
    return [{ ...step, count }];
  });
  return { plan, total: plan.reduce((acc, row) => acc + row.count, 0n) };
}

function duration(expr, env) {
  const tokens = expr.match(/[a-zA-Z][a-zA-Z0-9]*|\d+|[-+*^]/g);
  if (!tokens || tokens.join('') !== expr) throw new Error('invalid duration');
  let i = 0;
  const term = () => {
    const token = tokens[i++];
    return /^\d+$/.test(token) ? bi(token) : env[token];
  };
  function factor() {
    const x = term();
    if (tokens[i] !== '^') return x;
    i++;
    return x ** term();
  }
  function product() {
    let num = factor();
    while (tokens[i] === '*') { i++; num *= factor(); }
    return num;
  }
  let num = product();
  while (i < tokens.length) {
    const sign = tokens[i++];
    num = sign === '+' ? num + product() : num - product();
  }
  return num;
}
function region(entries, offset) {
  for (const entry of entries) {
    if (offset < entry.count) return { ...entry, offset };
    offset -= entry.count;
  }
  throw new Error('clock outside declared table');
}

export function makeClock(width, toy = {}) {
  const w = bi(width);
  const P0 = bi(toy.P0 ?? (1n << w));
  const q = bi(toy.q ?? w * w), A = bi(toy.A ?? w ** 3n), B = bi(toy.B ?? 128n * q);
  const v = bi(toy.v ?? w ** 4n), P = 5n * P0, d = bi(toy.d ?? 4n * w + 8n);
  const M = 128n * d, H0 = 2n * q + 2n, d0 = (2n * A + 4n) * H0;
  const G = 7n * P / (5n * v), J0 = bi(toy.J0 ?? (3n ** w / q));
  const evaluatorSteps = bi(toy.evaluatorSteps ?? w ** 64n), C = 64n * P0 + evaluatorSteps;
  const bounds = { P0, P, w, q, A, B, v, d, M, H0, d0, G, J0, C };
  const section = spec => spec.map(([op, expr]) => ({ op, count: duration(expr, bounds) }));
  const period = xs => xs.reduce((n, x) => {
    if (x.count < 0n) throw new RangeError('negative schedule phase');
    return n + x.count;
  }, 0n);
  const fine = section(control.schedule.fine), handles = section(control.schedule.handle);
  const groups = control.schedule.main.map(part => {
    const items = section(part.repeat), stride = period(items);
    return { items, stride, count: duration(part.count, bounds) * stride };
  });
  const s0 = groups[0].count * d0, T = period(groups) * d0;
  const sc = period(groups.slice(0, 4)) * d0;
  const verifyStart = sc + (4n * w ** 6n + 3n * C + 2n * P) * d0;
  const { plan, total } = repetitionPlan(P0, evaluatorSteps);
  if (total > C) throw new RangeError('repetition exceeds clock reservation');

  function decode(tau) {
    const grow = tau < s0;
    let op = region(fine, tau % H0).op, i = 0n, program = null, repetition = null;
    if (op === 'elementary') {
      op = region(handles, (tau % d0) / H0).op;
      if (op === 'main') {
        const group = region(groups, tau / d0);
        const main = region(group.items, group.offset % group.stride);
        const [name, arg] = main.op.split(':');
        op = name;
        if (name === 'shrink') i = bi(arg);
        if (name === 'repetition') {
          repetition = Number(arg);
          if (main.offset < total) program = region(plan, main.offset);
        }
      }
    }
    const offset = tau - verifyStart;
    let verifyOp = 'hold';
    if (offset === 0n) verifyOp = 'reset';
    if (offset > 0n && op !== 'ballot') {
      const phase = (offset - 1n) % (M + 1n);
      verifyOp = phase === 0n ? 'inject' : phase === M ? 'shift_last' : 'shift';
    }
    return { grow, op, i, program, repetition, verifyOp };
  }
  return { ...bounds, T, s0, sc, verifyStart, total, evaluatorSteps, decode };
}

export function verifierPatch(l, c, r, local, scale) {
  const { P, M, d } = scale;
  const leftLane = strict(c, r, P) ? r.leftLane : 0;
  const rightLane = strict(l, c, P) ? l.rightLane : 0;
  const patch = commands(verifier, 'verify', {
    c, verifyOp: local.verifyOp, leftLane, rightLane, M, theta: 4n * d,
    liveCount: c.outputs.filter(x => x !== null).length,
  });
  for (const key of ['fromLeft', 'fromRight']) {
    if (key in patch) patch[key] = BigInt(patch[key]);
  }
  return patch;
}

export function nativeFromListings(triple, env) {
  if (env.mode === 'halted') return null;
  const [l, c, r] = triple;
  const { P, T, A, s0, codec, mode, decode } = env;
  const piMin = -11n * P / 10n, piEnd = 21n * P / 10n;
  const local = c === null ? {} : decode(c.tau);
  const status = commands(control, 'structural', { l, c, r, P, A, mode,
    gl: grade(l, c, P), gr: grade(c, r, P), ...local });
  if (status === 'dead') return null;
  if (status === 'birth') {
    for (const [donor, other, dx] of [[l, r, 1n], [r, l, -1n]]) {
      if (donor === null) continue;
      const instruction = decode(donor.tau), proposed = donor.pi + dx;
      const bind = { donor, other, proposed, piMin, piEnd, P, T,
        bidOp: instruction.op, bidGrow: instruction.grow };
      if (commands(control, 'bid', bind)) {
        return { ...codec.defaultState(), X: codec.at(codec.neutralBody(), mod(proposed, codec.P0)),
          ...commands(control, 'birth_fields', bind) };
      }
    }
    return null;
  }
  if (local.op === 'ballot') {
    const decision = commands(verifier, 'ballot', {
      c, P, payloadVote: vote(c.outputs), filler: [1, 0n],
    });
    return decision === 'dead' ? null : {
      ...codec.defaultState(), cn: c.cn, temp: c.temp, ...decision, tau: 0n,
    };
  }
  const structural = commands(control, 'incumbent_advance', { c, P, T, s0, grow: local.grow });
  const verify = verifierPatch(l, c, r, local, env);
  const execute = typeof env.program === 'function' ? env.program : repetitionPatch;
  return { ...c, fromLeft: bi(c.fromLeft), fromRight: bi(c.fromRight), ...status, ...structural, ...verify, ...(local.program ? execute(triple, local, env) : {}) };
}

// Transaction runner on finite test rows. A null site is unavailable; the
// fixed toy rows never create new sites during a transaction.
export function runMail(cells, P0, route, type = 'input') {
  cells = cells.map(site => site === null ? null : { ...site });
  const P = bi(5 * P0);
  const fifth = site => Number(mod(site.pi, P) / bi(P0));
  const input = site => site[type === 'output' ? 'Y' : 'X'];
  const bank = route.bank ?? route.dest;
  const put = (site, value) => {
    const target = type === 'output' ? 'outputs' : 'inputs';
    site[target] = site[target].slice();
    site[target][type === 'output' ? route.bank : bank] = value;
  };
  if (route.k === 0) {
    for (const site of cells) if (site && fifth(site) === route.dest) put(site, input(site));
    return cells;
  }
  let mail = cells.map(site => site && fifth(site) === route.source ? input(site) : null);
  const dx = Math.sign(route.k);
  for (let j = 0; j < Math.abs(route.k) * P0; j++) {
    mail = cells.map((site, i) => {
      const neighbor = cells[i - dx] ?? null;
      if (!site || !neighbor) return null;
      const allowed = dx > 0 ? grade(neighbor, site, P) : grade(site, neighbor, P);
      return allowed > 0 ? mail[i - dx] : null;
    });
  }
  for (const [i, site] of cells.entries()) if (site && fifth(site) === route.dest) put(site, mail[i]);
  return cells;
}



