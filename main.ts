// Nonogram solver for make.fun bounty nonogram-solver-01-run-20261202.
// Design: exact DP line solver (forward/backward placement reachability) +
// queue propagation + failed-literal / consensus cell probing + cell DFS.
// All budgets are counted in work units (line-solve calls), never wall clock,
// so two runs on the same input write byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---- work budgets (line-solve calls) ----
let work = 0; // this puzzle
let globalWork = 0; // whole run
const GLOBAL_CAP = 900000;

// ---- exact line solver (DP over placements) ----
// Invariant worth noting: placing a block consumes its mandatory following
// separator, so the forward/backward tables jump over that cell (they land at
// end+1). A cell can therefore be empty in two ways: as an ordinary gap cell
// (prefix + suffix agree) or as the separator right after a block. The
// canEmpty derivation below checks both; forgetting the separator case
// wrongly forces cells and breaks multi-block lines. Likewise the fillable
// ranges must check the separator cell itself is not known-filled.
// Scratch reused across calls (single-threaded, deterministic).
const MAXN = 80;
const MAXM = 40;
const S = MAXM + 1;
const fwd = new Uint8Array((MAXN + 1) * S);
const bwd = new Uint8Array((MAXN + 1) * S);
const fillDiff = new Int16Array(MAXN + 2);

// clue: block lengths; known: Int8Array-ish of length n (-1 unknown, 0 empty, 1 filled).
// out: Int8Array of length n; forced value (0/1) or -1 when both possible.
// Returns 0 ok, 1 contradiction (no placement fits the known cells).
function solveLine(clue, known, n, out) {
  work++;
  globalWork++;
  const m = clue.length;
  for (let i = 0; i <= n; i++) {
    const base = i * S;
    for (let k = 0; k <= m; k++) {
      fwd[base + k] = 0;
      bwd[base + k] = 0;
    }
  }
  fwd[0] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * S;
    const nbase = (i + 1) * S;
    for (let k = 0; k <= m; k++) {
      if (!fwd[base + k]) continue;
      if (known[i] !== 1) fwd[nbase + k] = 1; // cell i empty
      if (k < m) {
        const b = clue[k];
        if (i + b <= n) {
          let ok = true;
          for (let j = i; j < i + b; j++) {
            if (known[j] === 0) { ok = false; break; }
          }
          if (ok && (i + b === n || known[i + b] !== 1)) {
            fwd[(i + b + (i + b < n ? 1 : 0)) * S + k + 1] = 1;
          }
        }
      }
    }
  }
  if (!fwd[n * S + m]) return 1;
  bwd[n * S + m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S;
    const nbase = (i + 1) * S;
    for (let k = m; k >= 0; k--) {
      let v = 0;
      if (known[i] !== 1 && bwd[nbase + k]) v = 1; // cell i empty
      if (k < m) {
        const b = clue[k];
        if (i + b <= n) {
          let ok = true;
          for (let j = i; j < i + b; j++) {
            if (known[j] === 0) { ok = false; break; }
          }
          if (ok) {
            const ni = i + b + (i + b < n ? 1 : 0);
            if (bwd[ni * S + k + 1]) v = 1;
          }
        }
      }
      bwd[base + k] = v;
    }
  }
  // Cells that can be empty: prefix uses k blocks, suffix from i+1 uses k..m-1,
  // or cell i is the mandatory separator right after block k-1 ending at i.
  const canEmpty = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    if (known[i] === 1) continue;
    const base = i * S;
    const nbase = (i + 1) * S;
    let ok = false;
    for (let k = 0; k <= m; k++) {
      if (fwd[base + k] && bwd[nbase + k]) { ok = true; break; }
    }
    if (!ok) {
      for (let k = 1; k <= m; k++) {
        const b = clue[k - 1];
        const s = i - b;
        if (s < 0) continue;
        if (!fwd[s * S + k - 1]) continue;
        if (!bwd[nbase + k]) continue;
        let good = true;
        for (let j = s; j < i; j++) {
          if (known[j] === 0) { good = false; break; }
        }
        if (good) { ok = true; break; }
      }
    }
    if (ok) canEmpty[i] = 1;
  }
  // Cells that can be filled: mark ranges covered by a placeable block start.
  for (let i = 0; i <= n; i++) fillDiff[i] = 0;
  for (let k = 0; k < m; k++) {
    const b = clue[k];
    for (let s = 0; s + b <= n; s++) {
      if (!fwd[s * S + k]) continue;
      const e = s + b;
      const ni = e + (e < n ? 1 : 0);
      if (!bwd[ni * S + k + 1]) continue;
      let ok = true;
      for (let j = s; j < e; j++) {
        if (known[j] === 0) { ok = false; break; }
      }
      if (ok && e < n && known[e] === 1) ok = false; // mandatory separator must be empty
      if (!ok) continue;
      fillDiff[s]++;
      fillDiff[e]--;
    }
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += fillDiff[i];
    const canF = run > 0 ? 1 : 0;
    const canE = canEmpty[i];
    if (!canF && !canE) return 1;
    if (canF && !canE) out[i] = 1;
    else if (canE && !canF) out[i] = 0;
    else out[i] = -1;
  }
  return 0;
}

// ---- propagation over the whole grid ----
// grid: Int8Array W*H, -1 unknown. initRows/initCols: line ids to seed the queue.
// budget: absolute work cap for this puzzle (work must stay below it).
// Returns 0 fixed point, 1 contradiction, 2 budget exhausted.
function propagate(W, H, rowClues, colClues, grid, initRows, initCols, budget) {
  const q = [];
  const inQ = new Uint8Array(H + W);
  const push = (id) => {
    if (!inQ[id]) { inQ[id] = 1; q.push(id); }
  };
  for (const r of initRows) push(r);
  for (const c of initCols) push(H + c);
  const lineKnown = new Int8Array(MAXN);
  const lineOut = new Int8Array(MAXN);
  let head = 0;
  while (head < q.length) {
    if (work >= budget || globalWork >= GLOBAL_CAP) return 2;
    const id = q[head++];
    inQ[id] = 0;
    if (id < H) {
      const r = id;
      let anyUnknown = false;
      for (let x = 0; x < W; x++) {
        lineKnown[x] = grid[r * W + x];
        if (lineKnown[x] === -1) anyUnknown = true;
      }
      if (!anyUnknown) continue;
      if (solveLine(rowClues[r], lineKnown, W, lineOut) === 1) return 1;
      for (let x = 0; x < W; x++) {
        if (lineOut[x] !== -1 && grid[r * W + x] === -1) {
          grid[r * W + x] = lineOut[x];
          push(H + x);
        }
      }
    } else {
      const c = id - H;
      let anyUnknown = false;
      for (let y = 0; y < H; y++) {
        lineKnown[y] = grid[y * W + c];
        if (lineKnown[y] === -1) anyUnknown = true;
      }
      if (!anyUnknown) continue;
      if (solveLine(colClues[c], lineKnown, H, lineOut) === 1) return 1;
      for (let y = 0; y < H; y++) {
        if (lineOut[y] !== -1 && grid[y * W + c] === -1) {
          grid[y * W + c] = lineOut[y];
          push(y);
        }
      }
    }
  }
  return 0;
}

function allRows(W, H) {
  const a = new Array(H);
  for (let i = 0; i < H; i++) a[i] = i;
  return a;
}
function allCols(W, H) {
  const a = new Array(W);
  for (let i = 0; i < W; i++) a[i] = i;
  return a;
}
function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) n++;
  return n;
}
function gridSolved(grid) {
  return countUnknown(grid) === 0;
}

// ---- failed-literal / consensus probing ----
// Try one value at cell idx on a copy; returns {status, grid}.
// status: 0 ok, 1 contradiction, 2 budget exhausted.
function tryValue(W, H, rowClues, colClues, grid, idx, value, budget) {
  const g = grid.slice();
  g[idx] = value;
  const r = (idx / W) | 0;
  const c = idx % W;
  const st = propagate(W, H, rowClues, colClues, g, [r], [c], budget);
  return { status: st, grid: g };
}

// One exhaustive probing sweep over all unknown cells (row-major, deterministic).
// Returns number of cells fixed in this sweep.
function probeSweep(W, H, rowClues, colClues, grid, budget) {
  let fixed = 0;
  const total = W * H;
  for (let idx = 0; idx < total; idx++) {
    if (grid[idx] !== -1) continue;
    if (work >= budget || globalWork >= GLOBAL_CAP) break;
    const r = (idx / W) | 0;
    const c = idx % W;
    const a = tryValue(W, H, rowClues, colClues, grid, idx, 1, budget);
    if (a.status === 2) break;
    const b = tryValue(W, H, rowClues, colClues, grid, idx, 0, budget);
    if (b.status === 2) break;
    if (a.status === 1 && b.status === 1) return fixed; // inconsistent (should not happen)
    if (a.status === 1) {
      grid[idx] = 0;
      fixed++;
      propagate(W, H, rowClues, colClues, grid, [r], [c], budget);
      continue;
    }
    if (b.status === 1) {
      grid[idx] = 1;
      fixed++;
      propagate(W, H, rowClues, colClues, grid, [r], [c], budget);
      continue;
    }
    // Consensus: cells determined identically in both branches.
    const changedRows = new Set();
    const changedCols = new Set();
    for (let i = 0; i < total; i++) {
      if (grid[i] === -1 && a.grid[i] !== -1 && a.grid[i] === b.grid[i]) {
        grid[i] = a.grid[i];
        fixed++;
        changedRows.add((i / W) | 0);
        changedCols.add(i % W);
      }
    }
    if (changedRows.size > 0) {
      propagate(W, H, rowClues, colClues, grid, [...changedRows], [...changedCols], budget);
    }
  }
  return fixed;
}

// ---- cell DFS with propagation ----
function pickBranchCell(W, H, grid) {
  // Most constrained line (fewest unknowns), row or column; first unknown cell in it.
  let bestIdx = -1;
  let bestUnknown = Infinity;
  for (let r = 0; r < H; r++) {
    let u = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[r * W + x] === -1) { u++; if (first < 0) first = r * W + x; }
    }
    if (u > 0 && u < bestUnknown) { bestUnknown = u; bestIdx = first; }
  }
  for (let c = 0; c < W; c++) {
    let u = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + c] === -1) { u++; if (first < 0) first = y * W + c; }
    }
    if (u > 0 && u < bestUnknown) { bestUnknown = u; bestIdx = first; }
  }
  return bestIdx;
}

function dfs(W, H, rowClues, colClues, grid, budget, depth) {
  if (work >= budget || globalWork >= GLOBAL_CAP) return 2;
  if (depth > 600) return 2;
  if (gridSolved(grid)) return 0;
  const idx = pickBranchCell(W, H, grid);
  if (idx < 0) return 0;
  const r = (idx / W) | 0;
  const c = idx % W;
  for (const value of [1, 0]) {
    if (work >= budget || globalWork >= GLOBAL_CAP) return 2;
    const g = grid.slice();
    g[idx] = value;
    const st = propagate(W, H, rowClues, colClues, g, [r], [c], budget);
    if (st === 1) continue;
    if (st === 2) return 2;
    const res = dfs(W, H, rowClues, colClues, g, budget, depth + 1);
    if (res === 0) {
      grid.set(g);
      return 0;
    }
    if (res === 2) return 2;
  }
  return 1;
}

// ---- one puzzle ----
function solvePuzzle(W, H, rowClues, colClues) {
  work = 0;
  const area = W * H;
  // Budgets in work units, scaled by size tier.
  let probeBudget;
  let dfsBudget;
  if (area <= 900) { probeBudget = 150000; dfsBudget = 100000; }
  else if (area <= 2600) { probeBudget = 250000; dfsBudget = 150000; }
  else { probeBudget = 8000; dfsBudget = 17000; }
  const grid = new Int8Array(area).fill(-1);
  const rows = allRows(W, H);
  const cols = allCols(W, H);
  let st = propagate(W, H, rowClues, colClues, grid, rows, cols, probeBudget + dfsBudget);
  if (st === 0 && gridSolved(grid)) return grid;
  // Probing rounds until a round fixes nothing or the probe budget is spent.
  if (st !== 1) {
    for (let round = 0; round < 12; round++) {
      if (work >= probeBudget) break;
      const fixed = probeSweep(W, H, rowClues, colClues, grid, probeBudget);
      if (fixed === 0) break;
      if (gridSolved(grid)) return grid;
    }
  }
  if (!gridSolved(grid) && work < probeBudget + dfsBudget) {
    const res = dfs(W, H, rowClues, colClues, grid, probeBudget + dfsBudget, 0);
    if (res === 0) return grid;
  }
  return grid;
}

// ---- main: solve every instance in the input dir ----
function parsePuzzle(text) {
  const lines = text.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const rowClues = [];
  const colClues = [];
  for (let i = 0; i < H; i++) {
    const parts = lines[1 + i].split(/\s+/).map(Number);
    rowClues.push(parts.length === 1 && parts[0] === 0 ? [] : parts);
  }
  for (let j = 0; j < W; j++) {
    const parts = lines[1 + H + j].split(/\s+/).map(Number);
    colClues.push(parts.length === 1 && parts[0] === 0 ? [] : parts);
  }
  return { W, H, rowClues, colClues };
}

for (const id of readdirSync(IN).sort()) {
  const p = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(p.W, p.H, p.rowClues, p.colClues);
  const outLines = [];
  for (let r = 0; r < p.H; r++) {
    let s = '';
    for (let x = 0; x < p.W; x++) {
      s += grid[r * p.W + x] === 1 ? '#' : '.';
    }
    outLines.push(s);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), outLines.join('\n') + '\n');
}
