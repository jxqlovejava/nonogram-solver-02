# nonogram-solver-01

Entry for the make.fun competition `nonogram-solver-01-run-20261202`: build the best
nonogram solver. One program (`main.ts`, Node 22) answers 10 puzzles in a single run
(60 s wall for the whole set), writing `/output/<id>/solution.txt` for each.

## Solver

- Exact line solving by forward/backward DP over each row/column's block clues
  (all placements consistent with known cells, take the intersection), iterated to a
  fixed point with dirty-line propagation.
- Root probing: every unknown cell tried both ways; forced values and agreements
  between the two trials stick. Probing stops early when a pass pays little.
- Depth-first search, branching on the line with the fewest consistent placements
  (MRV, counted by DP), falling back to single-cell branching. Budgets are counted
  in work units (line solves), never wall-clock time, so two runs are byte-identical.
- A puzzle that exhausts its budget is answered with its line-solved partial grid
  (valid format, 0 points) so every instance is always answered.

## Practice result

Practice set: 600,000 / 1,000,000 (i001–i006 solved, 10/10 answered), ~16 s.

## Run locally

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
