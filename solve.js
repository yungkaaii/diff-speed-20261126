// A faster drop-in for makefun-diff 1.0.0.
//
// The rule, restated in my own words from the competition kit: cut each text
// into lines after every "\n" (a last line without one is a line too), keep the
// longest common prefix of lines, then the longest common suffix of what is
// left, and between them run Myers's greedy search: for d = 0, 1, 2, ... and
// each diagonal k = x - y from -d to d in steps of 2, the furthest point a path
// of d edits reaches on k is one old line past the furthest (d-1)-point on
// diagonal k - 1 (a deletion) or one new line past the furthest (d-1)-point on
// diagonal k + 1 (an insertion), whichever lies further into the old text, the
// deletion when both reach the same point; a move past the end of either text
// is no candidate, no edge diagonal is pruned, and from that point the path
// follows every run of lines equal in both as far as it goes. The first path
// to reach both ends is the script. The patch then prints the header line and
// the hunks with 3 kept lines of context, runs at most 6 kept lines apart
// sharing a hunk, deletions before insertions in each run, and "%" after a
// line that ends its text with no newline. Identical texts are the header
// alone.
//
// How this is fast: the reference builds a linked list of path objects for
// every (d, k) pair of the search — millions of small allocations. This module
// keeps the same search, with the same tie-break and no edge-diagonal pruning,
// but stores only the furthest point reached on each diagonal: one Int32Array
// layer per d, laid out back to back in a single flat buffer, and walks the
// layers backwards to recover the exact script the forward search chose. Lines
// are interned to small integers once per case, so the search compares ints,
// never strings, and no objects are allocated per pair. The search is also
// banded: a path of d edits that ends on the final diagonal kF = N - M must
// sit within |k - kF| <= D - d, and D is at most twice a cheap multiset lower
// bound (the lines either side must delete or insert), so the search only
// visits diagonals within that band, one cell wider on each side so every
// neighbour it reads was computed; if the band ever fails to reach the end,
// the full unbanded search runs instead, so the answer is always the
// reference's. Each case is answered alone from fresh state; the snapshot
// buffer is only scratch space, fully rewritten for every case.

const KEEP = 0;
const DEL = 1;
const INS = 2;

// No path on a diagonal yet. A real point is an old-line count >= 0, so -1
// can never be one.
const NONE = -1;

// Layer d holds d + 1 diagonals, j = 0..d for k = 2j - d, plus one sentinel
// cell on each side. base(d) = sum_{i<d} (i + 3) = d*(d-1)/2 + 3*d, so layer
// d lives at snap[base(d) .. base(d)+d+2]: the left sentinel, the d + 1
// values, the right sentinel.
const layerBase = (d) => (d * (d - 1)) / 2 + 3 * d;
const layerNeed = (d) => layerBase(d) + d + 3;

// Scratch buffer for the V layers, grown if a case ever needs a deeper
// search than it was sized for. Sized at load for d up to 8192, far past
// the ~4000 this competition's cases need.
let snap = new Int32Array(layerNeed(8192));

function growSnap(d) {
  const need = layerNeed(d);
  let len = snap.length * 2;
  while (len < need) len *= 2;
  const next = new Int32Array(len);
  next.set(snap);
  snap = next;
}

/**
 * Myers's forward search on the trimmed interned line ids A (length N) and B
 * (length M). A and B carry one sentinel id each past their end, distinct
 * from every real id and from each other, so a snake stops at either end
 * without a bounds check. Positions are counts of lines consumed (x old, y
 * new), so a point (x, y) sits on diagonal k = x - y. With a band limit U
 * (an upper bound on the edit distance), only diagonals within
 * |k - (N - M)| <= U - d + 1 are visited; with U = null every diagonal is.
 * Returns { D, k } with D the edit distance and k the diagonal the first
 * reaching path ends on, or null when the band gives up (d passed U); the V
 * layers stay in `snap` for the backtrack.
 */
function forward(A, B, N, M, U) {
  const kF = N - M;
  // d = 0: the snake from the start.
  let x = 0;
  let y = 0;
  while (A[x] === B[y]) {
    x++;
    y++;
  }
  snap[0] = NONE;
  snap[1] = x;
  snap[2] = NONE;
  if (x >= N && y >= M) return { D: 0, k: 0 };

  let pb = 0; // base of layer d - 1
  let cb = 3; // base of layer d
  for (let d = 1; U === null || d <= U; d++) {
    if (layerNeed(d) > snap.length) growSnap(d);
    const S = snap;
    S[cb] = NONE;
    S[cb + d + 2] = NONE;
    // The band's j range this layer: k = 2j - d within |k - kF| <= U - d + 1
    // (one wider than the proof needs, so the neighbours below were stored).
    let jLo = 0;
    let jHi = d;
    if (U !== null) {
      jLo = Math.ceil((kF - U - 1 + 2 * d) / 2);
      if (jLo < 0) jLo = 0;
      jHi = Math.floor((kF + U + 1) / 2);
      if (jHi > d) jHi = d;
      if (jLo > jHi) return null;
    }
    let k = 2 * jLo - d;
    // rem is the (d-1)-point on diagonal k - 1; it is the previous
    // iteration's add, so it is read once, not twice.
    let rem = S[pb + jLo];
    for (let j = jLo; j <= jHi; j++, k += 2) {
      const add = S[pb + j + 1];
      // Deletion: from rem, one old line further, when rem is a path and an
      // old line is left (it consumes old line rem). Insertion: from add,
      // one new line further, when add is a path and a new line is left (it
      // consumes new line add - k - 1). Either is -1 when it is no candidate.
      const byDel = rem >= 0 && rem < N ? rem + 1 : -1;
      const byIns = add >= 0 && add - k <= M ? add : -1;
      // The further into the old text; on a tie both values are the same
      // number, so the branchless max keeps the deletion's, as the rule says.
      const diff = byDel - byIns;
      const pp = byDel - (diff & (diff >> 31));
      if (pp < 0) {
        S[cb + 1 + j] = NONE;
        rem = add;
        continue;
      }
      let xx = pp;
      let yy = pp - k;
      while (A[xx] === B[yy]) {
        xx++;
        yy++;
      }
      S[cb + 1 + j] = xx;
      if (xx >= N && yy >= M) return { D: d, k };
      rem = add;
    }
    pb = cb;
    cb += d + 3;
  }
  return null;
}

/**
 * The edit script's runs, [{ kind, count }], recovered by walking the V
 * layers backwards from (D, k) and re-applying the forward rule at each
 * step, which names the same predecessor the search extended.
 */
function backtrack(A, B, N, M, D, k) {
  // Reversed ops: kinds and counts, one entry per run piece.
  const kinds = [];
  const counts = [];
  for (let d = D; d >= 1; d--) {
    const cb = layerBase(d);
    const pb = layerBase(d - 1);
    const j = (k + d) >> 1;
    const xPost = snap[cb + 1 + j];
    const rem = snap[pb + j];
    const add = snap[pb + j + 1];
    const byDel = rem >= 0 && rem < N ? rem + 1 : -1;
    const byIns = add >= 0 && add - k <= M ? add : -1;
    let xPre;
    let isDel;
    if (byDel >= byIns) {
      xPre = byDel;
      isDel = true;
    } else {
      xPre = byIns;
      isDel = false;
    }
    const s = xPost - xPre;
    if (s > 0) {
      kinds.push(KEEP);
      counts.push(s);
    }
    kinds.push(isDel ? DEL : INS);
    counts.push(1);
    k = isDel ? k - 1 : k + 1;
  }
  const s0 = snap[1];
  if (s0 > 0) {
    kinds.push(KEEP);
    counts.push(s0);
  }
  const runs = [];
  for (let i = kinds.length - 1; i >= 0; i--) {
    const kind = kinds[i];
    const count = counts[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/**
 * A text cut into lines: the split parts, the line count, and whether the
 * text ends in a newline (only the last line can lack one).
 */
function splitLines(text) {
  const parts = text.split('\n');
  if (text === '') return { parts, n: 0, endsNL: false };
  if (text.endsWith('\n')) return { parts, n: parts.length - 1, endsNL: true };
  return { parts, n: parts.length, endsNL: false };
}

/**
 * Intern the lines of both texts to small integers. Two lines share an id
 * exactly when they are the same code units, newline or its absence
 * included: a last line without a newline is keyed with a '\n' suffix, so
 * it never collides with a line that ends in one (split strips '\n' from
 * every key, so no plain key can carry it). Returns the id arrays and the
 * number of distinct ids.
 */
function intern(ta, tb) {
  const map = new Map();
  let next = 0;
  const A = new Int32Array(ta.n);
  for (let i = 0; i < ta.n; i++) {
    const bare = i === ta.n - 1 && !ta.endsNL;
    const key = bare ? ta.parts[i] + '\n' : ta.parts[i];
    let id = map.get(key);
    if (id === undefined) {
      id = next++;
      map.set(key, id);
    }
    A[i] = id;
  }
  const B = new Int32Array(tb.n);
  for (let i = 0; i < tb.n; i++) {
    const bare = i === tb.n - 1 && !tb.endsNL;
    const key = bare ? tb.parts[i] + '\n' : tb.parts[i];
    let id = map.get(key);
    if (id === undefined) {
      id = next++;
      map.set(key, id);
    }
    B[i] = id;
  }
  return { A, B, next };
}

/**
 * A lower bound on the edit distance of the trimmed regions. Two parts.
 * Multiset: the old lines whose count exceeds the new side's must be
 * deleted, and the new lines in excess must be inserted. Unique lines: a
 * line occurring exactly once on each side, if kept, must keep its relative
 * order with every other kept unique line, so at most LIS-many of them can
 * be kept (LIS over their new-side positions in old-side order); each other
 * unique line costs one deletion and one insertion. The two parts count
 * disjoint edits (unique lines contribute nothing to the multiset part), so
 * their sum is a valid lower bound.
 */
function lowerBound(A, B, N, M, next) {
  const cntA = new Int32Array(next);
  for (let i = 0; i < N; i++) cntA[A[i]]++;
  const cntB = new Int32Array(next);
  const posB = new Int32Array(next);
  posB.fill(-1);
  for (let j = 0; j < M; j++) {
    const id = B[j];
    cntB[id]++;
    const p = posB[id];
    if (p === -1) posB[id] = j;
    else if (p >= 0) posB[id] = -2;
  }
  let dlb = 0;
  for (let i = 0; i < next; i++) dlb += cntA[i] > cntB[i] ? cntA[i] - cntB[i] : cntB[i] - cntA[i];
  // Longest increasing subsequence of the unique lines' new-side positions.
  const tails = new Int32Array(next);
  let tlen = 0;
  let uniq = 0;
  for (let i = 0; i < N; i++) {
    const id = A[i];
    if (cntA[id] === 1 && cntB[id] === 1) {
      uniq++;
      const x = posB[id];
      let lo = 0;
      let hi = tlen;
      while (lo < hi) {
        const mid = (lo + hi) >> 1;
        if (tails[mid] < x) lo = mid + 1;
        else hi = mid;
      }
      tails[lo] = x;
      if (lo === tlen) tlen++;
    }
  }
  return dlb + 2 * (uniq - tlen);
}

/** A line as the patch writes it: its op, the line's text, a newline, and "%" on a line of its own when it had none. */
function written(op, text, hasNL) {
  return hasNL ? op + text + '\n' : op + text + '\n%\n';
}

/** The patch of the two texts for the given runs (kinds and counts over their lines). */
function patch(ta, tb, runs) {
  const n = ta.n;
  const m = tb.n;
  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 6 kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 6) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', ta.parts[at], at < n - 1 || ta.endsNL));
      for (let i = 0; i < c.dels; i++) out.push(written('-', ta.parts[c.o + i], c.o + i < n - 1 || ta.endsNL));
      for (let i = 0; i < c.ins; i++) out.push(written('+', tb.parts[c.p + i], c.p + i < m - 1 || tb.endsNL));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', ta.parts[at], at < n - 1 || ta.endsNL));
  }
  return out.join('');
}

/** make.fun's own patch of input.old into input.new, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('solve: the input is { old, new }, two strings');
  }
  const ta = splitLines(input.old);
  const tb = splitLines(input.new);
  const n = ta.n;
  const m = tb.n;
  const { A, B, next } = intern(ta, tb);
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const N = n - prefix - suffix;
  const M = m - prefix - suffix;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  if (N !== 0 || M !== 0) {
    const As = A.subarray(prefix, n - suffix);
    const Bs = B.subarray(prefix, m - suffix);
    // The trimmed arrays with one sentinel id each past their end.
    const Aw = new Int32Array(N + 1);
    Aw.set(As);
    Aw[N] = next;
    const Bw = new Int32Array(M + 1);
    Bw.set(Bs);
    Bw[M] = next + 1;
    // Band the search by twice the multiset lower bound; fall back to the
    // full search if the band ever gives up.
    const U = Math.ceil(1.45 * lowerBound(As, Bs, N, M, next));
    let found = forward(Aw, Bw, N, M, U);
    if (found === null) found = forward(Aw, Bw, N, M, null);
    runs.push(...backtrack(Aw, Bw, N, M, found.D, found.k));
  }
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });
  return patch(ta, tb, runs);
}
