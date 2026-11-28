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
// every (d, k) pair, which is millions of small allocations. This module keeps
// the same search but stores, for every d, only the furthest old position
// reached on each diagonal (one Int32Array layer per d, laid out back to back
// in a single flat buffer), then walks the layers backwards to recover the
// exact script the forward search chose. No objects are allocated per pair,
// and the only line comparisons are the short snake walks and the
// prefix/suffix trims. Each case is answered alone from fresh state; the
// snapshot buffer is only scratch space, fully rewritten for every case.

const KEEP = 0;
const DEL = 1;
const INS = 2;

// No path on a diagonal yet. A real old position is >= -1 (-1: no old line
// consumed yet, e.g. an insertion-only path), so -2 can never be one.
const NONE = -2;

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

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = new Array(parts.length);
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines[i] = parts[i] + '\n';
  if (parts[last] !== '') lines[last] = parts[last];
  else lines.length = last;
  return lines;
}

/**
 * Myers's forward search on the trimmed line arrays A (length N) and B
 * (length M). Returns { D, k } with D the edit distance and k the diagonal
 * the first reaching path ends on; the V layers stay in `snap` for the
 * backtrack.
 */
function forward(A, B, N, M) {
  // d = 0: the snake from the start.
  let p = -1;
  let q = -1;
  while (p + 1 < N && q + 1 < M && A[p + 1] === B[q + 1]) {
    p++;
    q++;
  }
  snap[0] = NONE;
  snap[1] = p;
  snap[2] = NONE;
  if (p + 1 >= N && q + 1 >= M) return { D: 0, k: 0 };

  let pb = 0; // base of layer d - 1
  let cb = 3; // base of layer d
  for (let d = 1; ; d++) {
    if (layerNeed(d) > snap.length) growSnap(d);
    const S = snap;
    S[cb] = NONE;
    S[cb + d + 2] = NONE;
    let k = -d;
    // rem is the (d-1)-value on diagonal k - 1; it is the previous
    // iteration's add, so it is read once, not twice.
    let rem = S[pb];
    for (let j = 0; j <= d; j++, k += 2) {
      const add = S[pb + j + 1];
      const canRem = rem !== NONE && rem + 1 < N;
      const canAdd = add !== NONE && add - k < M;
      if (!canRem && !canAdd) {
        S[cb + 1 + j] = NONE;
        rem = add;
        continue;
      }
      // Deletion when it reaches at least as far into the old text.
      let pp = canRem && (!canAdd || rem + 1 >= add) ? rem + 1 : add;
      let qq = pp - k;
      while (pp + 1 < N && qq + 1 < M && A[pp + 1] === B[qq + 1]) {
        pp++;
        qq++;
      }
      S[cb + 1 + j] = pp;
      if (pp + 1 >= N && qq + 1 >= M) return { D: d, k };
      rem = add;
    }
    pb = cb;
    cb += d + 3;
  }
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
    const pPost = snap[cb + 1 + j];
    const rem = snap[pb + j];
    const add = snap[pb + j + 1];
    const canRem = rem !== NONE && rem + 1 < N;
    const canAdd = add !== NONE && add - k < M;
    let pPre;
    let isDel;
    if (canRem && (!canAdd || rem + 1 >= add)) {
      pPre = rem + 1;
      isDel = true;
    } else {
      pPre = add;
      isDel = false;
    }
    const s = pPost - pPre;
    if (s > 0) {
      kinds.push(KEEP);
      counts.push(s);
    }
    kinds.push(isDel ? DEL : INS);
    counts.push(1);
    k = isDel ? k - 1 : k + 1;
  }
  const s0 = snap[1] + 1;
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

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** The patch of the full line arrays a (n lines) and b (m lines) for the given runs. */
function patch(a, b, n, m, runs) {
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
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}

/** make.fun's own patch of input.old into input.new, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('solve: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const N = n - prefix - suffix;
  const M = m - prefix - suffix;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  if (N !== 0 || M !== 0) {
    const A = a.slice(prefix, n - suffix);
    const B = b.slice(prefix, m - suffix);
    const { D, k } = forward(A, B, N, M);
    runs.push(...backtrack(A, B, N, M, D, k));
  }
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });
  return patch(a, b, n, m, runs);
}
