// Nonogram solver for make.fun's nonogram-solver-01 (2 December 2026).
//
// Strategy: exact line solving (dynamic programming over block placements,
// intersecting every consistent placement) to a fixed point, full probing at
// the root (try each unknown cell both ways; a value that contradicts is
// ruled out), and depth-first search with incremental line solving at every
// node, branching on the first unknown cell of the line with the fewest
// unknown cells.
//
// Determinism: every budget is counted in work units (line solves and search
// nodes), never in wall-clock time, so two runs on the same set produce
// byte-identical output. The program reads no clock and no environment value
// other than MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Search-node budgets by puzzle area (10 puzzles share one 60 s wall; the
// big tier is near-unsolvable by cell search, so it gets a small budget and
// the time goes to the puzzles probing can crack).
const NODE_BUDGET_SMALL = 10000; // area <= 900
const NODE_BUDGET_MED = 40000; // area <= 2500
const NODE_BUDGET_LARGE = 3000; // bigger puzzles
// Probing: up to this many cells per pass, this many passes, and this many
// line solves in total. Big puzzles get only a token probe: single-cell
// probing finds almost nothing on them, and the work is better spent on the
// medium tier, where probing collapses the puzzle to a handful of unknowns.
const PROBE_MAX_CELLS = 100000;
const PROBE_MAX_PASSES = 6;
const PROBE_WORK_MED = 300000;
const PROBE_WORK_LARGE = 3000;

// ---- puzzle parsing ----
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---- scratch buffers, reused across calls (single-threaded, sequential) ----
const scratch = {
  emptyBefore: new Int32Array(128),
  filledBefore: new Int32Array(128),
  fwd: new Uint8Array(64 * 130),
  bwd: new Uint8Array(64 * 130),
  canEmpty: new Uint8Array(128),
  fillMark: new Int32Array(129),
  rowBuf: new Int8Array(128),
  rowOut: new Int8Array(128),
  colBuf: new Int8Array(128),
  colOut: new Int8Array(128),
};
function ensureScratch(L, k) {
  if (scratch.emptyBefore.length < L + 1) {
    const n = L + 1;
    scratch.emptyBefore = new Int32Array(n);
    scratch.filledBefore = new Int32Array(n);
    scratch.canEmpty = new Uint8Array(n);
    scratch.fillMark = new Int32Array(n + 1);
    scratch.rowBuf = new Int8Array(n);
    scratch.rowOut = new Int8Array(n);
    scratch.colBuf = new Int8Array(n);
    scratch.colOut = new Int8Array(n);
  }
  if (scratch.fwd.length < (k + 1) * (L + 1) || scratch.bwd.length < (k + 1) * (L + 2)) {
    const n = (k + 1) * (L + 2);
    scratch.fwd = new Uint8Array(n);
    scratch.bwd = new Uint8Array(n);
  }
}

// ---- one line solved exactly ----
// line: Int8Array of UNKNOWN/FILLED/EMPTY of exactly the clue's length,
// clue: block lengths. Writes into out the cells every placement agrees on;
// returns false on contradiction. DP: fwd[j][i] = blocks 0..j-1 fit in
// [0,i); bwd[j][i] = blocks j..k-1 fit in [i,L).
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  ensureScratch(L, k);
  const emptyBefore = scratch.emptyBefore;
  const filledBefore = scratch.filledBefore;
  emptyBefore[0] = 0;
  filledBefore[0] = 0;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;

  const W1 = L + 1;
  const fwd = scratch.fwd;
  fwd.fill(0, 0, (k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (line[i - 1] !== FILLED && fwd[base + i - 1]) ok = 1;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] ? 1 : 0;
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1]) ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (!fwd[k * W1 + L]) return false;

  const W2 = L + 2;
  const bwd = scratch.bwd;
  bwd.fill(0, 0, (k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1]) ok = 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] ? 1 : 0;
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1]) ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }

  // Cells that may be empty: some split j with fwd[j][c] and bwd[j][c+1].
  const canEmpty = scratch.canEmpty;
  canEmpty.fill(0, 0, L);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] && bwd[j * W2 + c + 1]) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // Cells covered by at least one valid placement of some block.
  const fillMark = scratch.fillMark;
  fillMark.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1];
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1];
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (line[c] === FILLED) {
      if (!f) return false;
      out[c] = FILLED;
      continue;
    }
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ---- line solving to a fixed point (dirty rows/cols only) ----
function lineSolve(puzzle, grid, budget, dirtyRows, dirtyCols) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  ensureScratch(W > H ? W : H, 0);
  const rowBuf = scratch.rowBuf;
  const rowOut = scratch.rowOut;
  const colBuf = scratch.colBuf;
  const colOut = scratch.colOut;
  let work = 0;
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(rowBuf.subarray(0, W), rows[y], rowOut.subarray(0, W))) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(colBuf.subarray(0, H), cols[x], colOut.subarray(0, H))) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) return { status: 'stuck', work };
  }
  return { status: verify(puzzle, grid) ? 'solved' : 'contradiction', work };
}

function lineClue(cells) {
  const out = [];
  let r = 0;
  for (const c of cells) {
    if (c === FILLED) r++;
    else if (r > 0) {
      out.push(r);
      r = 0;
    }
  }
  if (r > 0) out.push(r);
  return out;
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    if (!same(lineClue(Array.from({ length: H }, (_, y) => grid[y * W + x])), cols[x])) return false;
  }
  return true;
}

// ---- probing ----
// One trial: set cell to value, line-solve from that cell's row/col.
function trial(puzzle, grid, cell, value, budget) {
  const g = grid.slice();
  g[cell] = value;
  const { width: W, height: H } = puzzle;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const r = lineSolve(puzzle, g, budget, dr, dc);
  return { grid: g, status: r.status, work: r.work };
}

// Probe the most constrained unknown cells first (fewest unknowns in their
// row/column), up to PROBE_MAX_CELLS per pass, PROBE_MAX_PASSES passes, and
// `budget` line solves in total. Returns {status, work}.
function probe(puzzle, grid, budget) {
  let work = 0;
  const r = lineSolve(puzzle, grid, budget - work);
  work += r.work;
  if (r.status !== 'stuck' || work > budget) return { status: r.status, work };
  const { width: W, height: H } = puzzle;
  for (let pass = 0; pass < PROBE_MAX_PASSES; pass++) {
    const rowUnk = new Int32Array(H);
    const colUnk = new Int32Array(W);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) {
          rowUnk[y]++;
          colUnk[x]++;
        }
      }
    }
    const cells = [];
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN) continue;
      const y = (i / W) | 0;
      const x = i % W;
      cells.push({ cell: i, score: rowUnk[y] < colUnk[x] ? rowUnk[y] : colUnk[x] });
    }
    cells.sort((a, b) => a.score - b.score || a.cell - b.cell);
    let moved = false;
    let probed = 0;
    for (const { cell } of cells) {
      if (probed >= PROBE_MAX_CELLS) break;
      if (grid[cell] !== UNKNOWN) continue;
      probed++;
      const a = trial(puzzle, grid, cell, FILLED, budget - work);
      work += a.work;
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved', work };
      }
      const b = trial(puzzle, grid, cell, EMPTY, budget - work);
      work += b.work;
      if (work > budget) return { status: 'stuck', work };
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return { status: 'solved', work };
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return { status: 'contradiction', work };
      }
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          const rr = lineSolve(puzzle, grid, budget - work);
          work += rr.work;
          if (rr.status !== 'stuck') return { status: rr.status, work };
          if (work > budget) return { status: 'stuck', work };
        }
      }
      if (changed) moved = true;
    }
    if (!moved) break;
    const rr = lineSolve(puzzle, grid, budget - work);
    work += rr.work;
    if (rr.status !== 'stuck') return { status: rr.status, work };
    if (work > budget) return { status: 'stuck', work };
  }
  return { status: 'stuck', work };
}

// ---- branching: first unknown cell of the line with the fewest unknowns ----
function branchCell(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// ---- search: DFS with incremental line solving at every node ----
function solvePuzzle(puzzle) {
  const area = puzzle.width * puzzle.height;
  const nodeBudget = area <= 900 ? NODE_BUDGET_SMALL : area <= 2500 ? NODE_BUDGET_MED : NODE_BUDGET_LARGE;
  const grid = new Int8Array(area);
  let nodes = 0;
  let out = false; // node budget exhausted
  let solution = null;

  const visit = (g, depth, dr, dc) => {
    if (out || solution) return;
    if (++nodes > nodeBudget) {
      out = true;
      return;
    }
    const status = lineSolve(puzzle, g, Infinity, dr, dc).status;
    if (status === 'contradiction') return;
    if (status === 'solved') {
      solution = g;
      return;
    }
    const cell = branchCell(puzzle, g);
    if (cell < 0) return;
    const { width: W, height: H } = puzzle;
    for (const v of [FILLED, EMPTY]) {
      const h = g.slice();
      h[cell] = v;
      const ndr = new Uint8Array(H);
      const ndc = new Uint8Array(W);
      ndr[(cell / W) | 0] = 1;
      ndc[cell % W] = 1;
      visit(h, depth + 1, ndr, ndc);
      if (out || solution) return;
    }
  };

  // Root: line solve, then probe.
  const first = lineSolve(puzzle, grid, Infinity);
  if (first.status === 'solved') return { grid, solved: true };
  if (first.status === 'contradiction') return { grid, solved: false };
  const pr = probe(puzzle, grid, area <= 2500 ? PROBE_WORK_MED : PROBE_WORK_LARGE);
  if (pr.status === 'solved') return { grid, solved: true };
  if (pr.status === 'contradiction') return { grid, solved: false };
  // The grid is already at a fixed point: start the search with no dirty
  // lines; only the branched cell's row/col get dirty.
  visit(grid, 0, new Uint8Array(puzzle.height), new Uint8Array(puzzle.width));
  if (solution) return { grid: solution, solved: true };
  return { grid, solved: false };
}

// ---- main ----
function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { grid } = solvePuzzle(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
