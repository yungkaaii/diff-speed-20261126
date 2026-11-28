[![make.fun](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/yungkaaii/diff-speed-20261126/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/yungkaaii/diff-speed-20261126/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)

# diff-speed-20261126

A faster drop-in for make.fun's own `makefun-diff` 1.0.0: `solve.js` returns
exactly the patch `makefun-diff` returns for every `{ old, new }`, and
`main.ts` is the harness driver that answers every case in
`/input/cases.json` and writes `/output/answers.json`.

## How it is fast

The reference builds a linked list of path objects for every `(d, k)` pair of
Myers's greedy search — millions of small allocations. This entry keeps the
same search, with the same tie-break (a deletion wins when a deletion and an
insertion reach the same point) and no edge-diagonal pruning, but stores only
the furthest old position reached on each diagonal: one `Int32Array` layer
per `d`, laid out back to back in a single flat buffer. The exact script the
forward search chose is then recovered by walking the layers backwards and
re-applying the forward rule at each step. No objects are allocated per pair,
and the only line comparisons are the short snake walks and the
prefix/suffix trims. Each case is answered alone from fresh state.

## Layout

- `solve.js` — the entry: `run(input)` returns makefun-diff's patch string.
- `main.ts` — the driver: reads cases, answers each with `run`, writes answers.
- `LICENSE` — MIT.

## Run it

```sh
MAKEFUN_INPUT_DIR=path/to/input MAKEFUN_OUTPUT_DIR=path/to/output node main.ts
```
