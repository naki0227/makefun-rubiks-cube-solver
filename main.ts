// Rubik's cube solver: Herbert Kociemba's two-phase algorithm, implemented here from the
// published algorithm (coordinates, move tables, pruning tables, iterative-deepening search).
// Reads /input/<id>/cube.txt (54 facelets, Kociemba order), writes /output/<id>/solution.txt.
// Deterministic: the search is bounded by a fixed node count, never by the wall clock.
// Phase 1 reaches the subgroup <U,D,R2,F2,L2,B2> (oriented cube, UD-slice edges in place);
// phase 2 solves inside it. The search keeps improving the best solution found until the
// per-cube node budget is spent, so it beats a "first solution" two-phase solver.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- the cube
const FACES = 'URFDLB';
// The six face turns as cubie permutations and orientation changes (Kociemba's model).
// cp[to] is the corner now at position `to`, taken from position cp[to]; co[to] its twist.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
class Cube {
  constructor() {
    this.cp = [0, 1, 2, 3, 4, 5, 6, 7]; this.co = [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]; this.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  turn(f) { // one clockwise quarter turn of face f
    const m = BASIC[f];
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let i = 0; i < 8; i++) { const s = m.cp[i], v = this.cp[s]; cp[i] = v; co[i] = v < 0 ? 0 : (this.co[s] + m.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { const s = m.ep[i], v = this.ep[s]; ep[i] = v; eo[i] = v < 0 ? 0 : (this.eo[s] + m.eo[i]) % 2; }
    this.cp = cp; this.co = co; this.ep = ep; this.eo = eo;
  }
}
// Facelet slots of each corner / edge position (Kociemba's net, faces U,R,F,D,L,B).
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const CKEY = {}; const EKEY = {};
for (let i = 0; i < 8; i++) CKEY[[...CC[i]].sort().join('')] = i;
for (let i = 0; i < 12; i++) EKEY[[...EC[i]].sort().join('')] = i;
function cubeFromFacelets(s) {
  const c = new Cube();
  for (let i = 0; i < 8; i++) {
    const f = CF[i], cols = [s[f[0]], s[f[1]], s[f[2]]];
    c.cp[i] = CKEY[[...cols].sort().join('')];
    c.co[i] = cols.findIndex((ch) => ch === 'U' || ch === 'D'); // slot holding the U/D colour
  }
  for (let i = 0; i < 12; i++) {
    const f = EF[i], cols = [s[f[0]], s[f[1]]];
    const piece = EKEY[[...cols].sort().join('')];
    c.ep[i] = piece;
    c.eo[i] = cols.indexOf(EC[piece][0]); // slot holding the piece's primary colour
  }
  return c;
}
const cornerParity = (c) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
};

// ---------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const cnk = (n, k) => {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 0; i < k; i++) { r *= n - i; r /= i + 1; }
  return r;
};
// Permutation coordinate: pieces lo..hi among n positions.
// index = combination-rank * k! + Lehmer-rank. fromEnd counts positions from the far end
// for the combination part; the permutation sequence is always in ascending position order,
// so that index 0 is the solved arrangement.
function permGet(perm, lo, hi, n, fromEnd) {
  const k = hi - lo + 1, apos = [], aseq = [];
  for (let i = 0; i < n; i++) { const v = perm[i]; if (v >= lo && v <= hi) { apos.push(i); aseq.push(v); } }
  let comb = 0;
  if (!fromEnd) {
    for (let j = 0; j < k; j++) comb += cnk(apos[j], j + 1);
  } else {
    const q = apos.map((p) => n - 1 - p).sort((a, b) => a - b);
    for (let j = 0; j < k; j++) comb += cnk(q[j], j + 1);
  }
  let pr = 0;
  const avail = [];
  for (let v = lo; v <= hi; v++) avail.push(v);
  for (let j = 0; j < k; j++) { const ix = avail.indexOf(aseq[j]); pr = pr * (k - j) + ix; avail.splice(ix, 1); }
  return comb * FACT[k] + pr;
}
function permSet(index, lo, hi, n, fromEnd, perm) {
  const k = hi - lo + 1;
  let pr = index % FACT[k], comb = (index / FACT[k]) | 0;
  const q = new Array(k);
  for (let j = k - 1; j >= 0; j--) {
    let p = j;
    while (cnk(p + 1, j + 1) <= comb) p++;
    q[j] = p; comb -= cnk(p, j + 1);
  }
  const apos = new Array(k);
  if (!fromEnd) for (let j = 0; j < k; j++) apos[j] = q[j];
  else for (let j = 0; j < k; j++) apos[j] = n - 1 - q[k - 1 - j];
  const avail = [];
  for (let v = lo; v <= hi; v++) avail.push(v);
  const seq = new Array(k);
  for (let j = 0; j < k; j++) { const f = FACT[k - 1 - j], d = (pr / f) | 0; pr %= f; seq[j] = avail[d]; avail.splice(d, 1); }
  for (let i = 0; i < n; i++) perm[i] = -1;
  for (let j = 0; j < k; j++) perm[apos[j]] = seq[j];
}
const COORD = {
  twist: {
    get(c) { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + c.co[i]; return v; },
    set(c, v) { let s = 0; for (let i = 6; i >= 0; i--) { c.co[i] = v % 3; s += v % 3; v = (v / 3) | 0; } c.co[7] = (3 - (s % 3)) % 3; },
  },
  flip: {
    get(c) { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + c.eo[i]; return v; },
    set(c, v) { let s = 0; for (let i = 10; i >= 0; i--) { c.eo[i] = v % 2; s += v % 2; v = (v / 2) | 0; } c.eo[11] = (2 - (s % 2)) % 2; },
  },
  frtobr: { get(c) { return permGet(c.ep, 8, 11, 12, true); }, set(c, v) { permSet(v, 8, 11, 12, true, c.ep); c.eo.fill(0); } },
  urftodlf: { get(c) { return permGet(c.cp, 0, 5, 8, false); }, set(c, v) { permSet(v, 0, 5, 8, false, c.cp); c.co.fill(0); } },
  urtodf: { get(c) { return permGet(c.ep, 0, 5, 12, false); }, set(c, v) { permSet(v, 0, 5, 12, false, c.ep); c.eo.fill(0); } },
  urtoul: { get(c) { return permGet(c.ep, 0, 2, 12, false); }, set(c, v) { permSet(v, 0, 2, 12, false, c.ep); c.eo.fill(0); } },
  ubtodf: { get(c) { return permGet(c.ep, 3, 5, 12, false); }, set(c, v) { permSet(v, 3, 5, 12, false, c.ep); c.eo.fill(0); } },
};
const N_TWIST = 2187, N_FLIP = 2048, N_FRTOBR = 11880, N_SLICE = 495, N_URFTODLF = 20160, N_URTODF = 20160, N_URTOUL = 1320, N_UBTODF = 1320;

// ---------------------------------------------------------------- tables
let TW, FL, FB, UF, UD, UL, UB, SM, MERGE, PTW, PFL, PUD, PUR;
function buildMoveTable(coord, size) {
  const t = new Int32Array(size * 18);
  for (let i = 0; i < size; i++) {
    const c = new Cube();
    coord.set(c, i);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) { c.turn(f); const v = coord.get(c); t[i * 18 + f * 3 + p] = v < size ? v : -1; }
      c.turn(f);
    }
  }
  return t;
}
function buildPrune(size, moves, next) {
  const t = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  t[0] = 0;
  let qh = 0, qt = 1;
  q[0] = 0;
  while (qh < qt) {
    const idx = q[qh++], d = t[idx];
    for (let k = 0; k < moves.length; k++) {
      const j = next(idx, moves[k]);
      if (t[j] === 255) { t[j] = d + 1; q[qt++] = j; }
    }
  }
  return t;
}
const ALL18 = Array.from({ length: 18 }, (_, m) => m);
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
function initTables() {
  if (TW) return;
  TW = buildMoveTable(COORD.twist, N_TWIST);
  FL = buildMoveTable(COORD.flip, N_FLIP);
  FB = buildMoveTable(COORD.frtobr, N_FRTOBR);
  UF = buildMoveTable(COORD.urftodlf, N_URFTODLF);
  UD = buildMoveTable(COORD.urtodf, N_URTODF);
  UL = buildMoveTable(COORD.urtoul, N_URTOUL);
  UB = buildMoveTable(COORD.ubtodf, N_UBTODF);
  SM = new Int32Array(N_SLICE * 18); // UD-slice position set after a move (perm-independent)
  for (let s = 0; s < N_SLICE; s++) for (let m = 0; m < 18; m++) SM[s * 18 + m] = (FB[s * 24 * 18 + m] / 24) | 0;
  MERGE = new Int32Array(336 * 336); // URtoDF from URtoUL + UBtoDF (only valid inside the slice)
  {
    const a = new Cube(), b = new Cube();
    for (let x = 0; x < 336; x++) for (let y = 0; y < 336; y++) {
      COORD.urtoul.set(a, x); COORD.ubtodf.set(b, y);
      let bad = false;
      for (let i = 0; i < 12; i++) if (a.ep[i] !== -1) { if (b.ep[i] !== -1) { bad = true; break; } b.ep[i] = a.ep[i]; }
      MERGE[x * 336 + y] = bad ? -1 : COORD.urtodf.get(b);
    }
  }
  PTW = buildPrune(N_TWIST * N_SLICE, ALL18, (i, m) => TW[((i / N_SLICE) | 0) * 18 + m] * N_SLICE + SM[(i % N_SLICE) * 18 + m]);
  PFL = buildPrune(N_FLIP * N_SLICE, ALL18, (i, m) => FL[((i / N_SLICE) | 0) * 18 + m] * N_SLICE + SM[(i % N_SLICE) * 18 + m]);
  const par = (p, m) => p ^ ((m % 3 !== 1) ? 1 : 0);
  PUD = buildPrune(N_URFTODLF * 24 * 2, MOVES2, (i, m) => (UF[((i / 48) | 0) * 18 + m] * 24 + FB[(((i / 2) | 0) % 24) * 18 + m]) * 2 + par(i % 2, m));
  PUR = buildPrune(N_URTODF * 24 * 2, MOVES2, (i, m) => (UD[((i / 48) | 0) * 18 + m] * 24 + FB[(((i / 2) | 0) % 24) * 18 + m]) * 2 + par(i % 2, m));
}

// ---------------------------------------------------------------- search
const IN2 = new Uint8Array(18);
for (const m of MOVES2) IN2[m] = 1;
// Moves allowed after a move of face `last` (no face twice running; opposite faces only
// in the order U D, R L, F B, since opposite faces commute).
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let f = 0; f < 6; f++) if (last === 6 || (f !== last && f !== last - 3)) for (let p = 0; p < 3; p++) out.push(f * 3 + p);
  return out;
});
const NEXT2 = Array.from({ length: 7 }, (_, last) => MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3)));
const dist1 = (flip, twist, slice) => Math.max(PFL[flip * N_SLICE + slice], PTW[twist * N_SLICE + slice]);
const dist2 = (urd, urf, sperm, parity) => Math.max(PUR[(urd * 24 + sperm) * 2 + parity], PUD[(urf * 24 + sperm) * 2 + parity]);
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

const path = new Int8Array(32);
let nodesUsed = 0, nodeLimit = 0, exhausted = false;
let best = null, bestLen = 23;
let S0 = null; // initial coordinates of the cube being solved

function phase2(depth, togo, urd, urf, sperm, parity, last) {
  if (++nodesUsed > nodeLimit) { exhausted = true; return -1; }
  const d = dist2(urd, urf, sperm, parity);
  if (d === 0) return depth;
  if (d > togo) return -1;
  const ms = NEXT2[last];
  for (let k = 0; k < ms.length; k++) {
    const m = ms[k];
    path[depth] = m;
    const r = phase2(depth + 1, togo - 1, UD[urd * 18 + m], UF[urf * 18 + m], FB[sperm * 18 + m], parity ^ ((m % 3 !== 1) ? 1 : 0), (m / 3) | 0);
    if (r >= 0) return r;
    if (exhausted) return -1;
  }
  return -1;
}
function tryPhase2(depth) {
  if (depth > 0 && IN2[path[depth - 1]]) return; // canonical boundary: a phase-2 move belongs to phase 2
  let urf = S0.urf, urtoul = S0.urtoul, ubtodf = S0.ubtodf, frtobr = S0.frtobr, parity = S0.parity;
  for (let i = 0; i < depth; i++) {
    const m = path[i];
    urf = UF[urf * 18 + m]; urtoul = UL[urtoul * 18 + m]; ubtodf = UB[ubtodf * 18 + m];
    frtobr = FB[frtobr * 18 + m]; parity ^= (m % 3 !== 1) ? 1 : 0;
  }
  const urd = MERGE[urtoul * 336 + ubtodf];
  if (urd < 0) return;
  const d2min = dist2(urd, urf, frtobr, parity);
  const d2max = bestLen - 1 - depth;
  for (let d2 = d2min; d2 <= d2max; d2++) {
    const r = phase2(depth, d2, urd, urf, frtobr, parity, depth === 0 ? 6 : (path[depth - 1] / 3) | 0);
    if (r >= 0) { best = Array.from(path.subarray(0, r)); bestLen = r; return; }
    if (exhausted) return;
  }
}
function phase1(depth, togo, flip, twist, slice, last) {
  if (++nodesUsed > nodeLimit) { exhausted = true; return; }
  if (togo === 0) { if (dist1(flip, twist, slice) === 0) tryPhase2(depth); return; }
  if (dist1(flip, twist, slice) > togo) return;
  const ms = NEXT1[last];
  for (let k = 0; k < ms.length; k++) {
    const m = ms[k];
    path[depth] = m;
    phase1(depth + 1, togo - 1, FL[flip * 18 + m], TW[twist * 18 + m], SM[slice * 18 + m], (m / 3) | 0);
    if (exhausted) return;
  }
}
// Shortest two-phase solution found within `budget` search nodes.
function solveCube(cube, budget) {
  const flip0 = COORD.flip.get(cube), twist0 = COORD.twist.get(cube), frtobr0 = COORD.frtobr.get(cube);
  S0 = {
    flip: flip0, twist: twist0, frtobr: frtobr0,
    urf: COORD.urftodlf.get(cube), urtoul: COORD.urtoul.get(cube), ubtodf: COORD.ubtodf.get(cube),
    parity: cornerParity(cube),
  };
  const slice0 = (frtobr0 / 24) | 0;
  nodesUsed = 0; nodeLimit = budget; exhausted = false;
  best = null; bestLen = 23;
  const d1min = dist1(flip0, twist0, slice0);
  for (let d1 = d1min; d1 < bestLen && !exhausted; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return best;
}

// ---------------------------------------------------------------- driver
const MAX_PER_CUBE = 30000000; // node budget cap per cube
const TOTAL_NODES = 300000000; // node budget pool for the whole set
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
let pool = TOTAL_NODES;
for (const id of readdirSync(I).sort()) {
  const cube = cubeFromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const budget = Math.min(MAX_PER_CUBE, pool);
  const moves = solveCube(cube, budget);
  pool -= nodesUsed;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
