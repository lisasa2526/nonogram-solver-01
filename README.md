# nonogram-solver-01

A nonogram (paint-by-numbers) solver for make.fun's `nonogram-solver-01`
competition (2 December 2026). One program, `main.ts`, answers a whole set
of 10 puzzles in one run under a single 60-second wall budget.

## How it works

- **Exact line solving.** Each row/column is solved by dynamic programming
  over block placements: every placement consistent with the clue and the
  known cells is enumerated, and only the cells all placements agree on are
  set. Lines are re-solved to a fixed point with dirty-line tracking.
- **Probing.** At the root, each unknown cell is tried both ways; a value
  that contradicts the clues is ruled out, and cells both trials agree on
  are set. On the medium tier this collapses the puzzle to a handful of
  unknown cells.
- **Backtracking search.** Depth-first search with incremental line solving
  at every node, branching on the first unknown cell of the line with the
  fewest unknown cells. Node budgets are scaled by puzzle area; the 60–70
  tier gets a small budget because single-cell search barely moves it.

All budgets are counted in work units (line solves and search nodes), never
in wall-clock time, so two runs on the same set produce byte-identical
output. No clock is read.

## Run

```sh
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

Reads `<input>/<id>/puzzle.txt` for each instance and writes
`<output>/<id>/solution.txt`.

## Practice-set score

600,000 / 1,000,000 on the kit's practice set (solves i001–i006; the four
60–70 puzzles stay unsolved). The house baseline `line-guess 1.0.0` scores
200,000 on the same set.

## License

MIT — see `LICENSE`.
