# Benchmarks

`Bench/run.sh` generates the problems below (with [`gen.py`](gen.py)) and times `egrind` against `grind`; [`heartbeats.py`](heartbeats.py) counts the work each does. Run `Bench/run.sh --mathlib` to also time the category-theory goals in [`MathlibTest/Bench/`](../MathlibTest/Bench/).

Each time is the best of 3 wall-clock runs of the file, minus the best run of the same file with `sorry`. Measured on Lean `v4.37.1`, Apple Silicon:

| Problem | What it exercises | `egrind` | `grind` |
|---|---|---|---|
| `Chain1000` | 1000 chained equations under 4 nested applications: union-find, signature table | 22 ms | 126 ms |
| `Chain4000` | the same with 4000 equations: scaling | 93 ms | 1671 ms |
| `Commute400` | moving `f` past `g` (8 rounds) with 400 decoy terms that also match the rule: inverted path index | 31 ms | fails¹ |
| `Rules40` | 40 rules on one symbol, of which only one applies: code trees, head-symbol index | 9 ms | 25 ms |
| `Deep200` | one equation at the bottom of a term 200 levels deep: congruence propagation | 12 ms | 6 ms |
| `Assoc6` | re-associating a product of 6 atoms: equality saturation | ~0 ms | ~0 ms |
| `Category100` | 100 functor and isomorphism goals on Mathlib (`--mathlib`) | 19 ms | 56 ms |

¹ `grind` gives up after reaching its limit of 1000 rule instances. (An earlier version of `run.sh` missed this error and reported 98 ms.)

## Heartbeats

[`heartbeats.py`](heartbeats.py) counts the heartbeats each tactic call of `egrind`, `cgrind` and `grind` uses, in thousands (the unit of `maxHeartbeats`). Heartbeats count Lean's small memory allocations, so they measure work done rather than time. They are the same on every machine and need only one run, and they are not affected by `egrind` running in the interpreter while `grind` is compiled.

| Problem | `egrind` | `cgrind` | `grind` | `grind` / `egrind` | `grind` / `cgrind` |
|---|---|---|---|---|---|
| `Chain1000` | 229 | 235 | 5,640 | 25× | 24× |
| `Chain4000` | 909 | 915 | 70,577 | 78× | 77× |
| `Commute400` | 308 | 313 | fails | | |
| `Rules40` | 14 | 19 | 1,312 | 94× | 69× |
| `Deep200` | 72 | 142 | 419 | 6× | 3× |
| `Assoc6` | 23 | 28 | 68 | 3× | 2.4× |
| `Category100` | 3,176 | 4,320 | 21,530 | 7× | 5× |

`egrind` and `cgrind` use less work on every problem, including `Deep200` and `Assoc6`, where `grind` is as fast or faster by the clock. There, `grind`'s compiled code makes up for doing more work. `cgrind` runs the `egrind` problems with `cgrind` in place of `egrind`; it costs a little more because it also runs `intros`, `dsimp only` and `ext`.

Notes:

- Wall time includes Lean's parallel checking of independent theorems, so small problems (`Assoc6`) can disappear into the baseline.
- Since `egrind` also normalizes terms by definitional unfolding (projections of structures, definitions such as `F ⋙ G`), it does a little more work per term than before; `Chain4000` went from 59 ms to 93 ms.
- `egrind` runs in Lean's interpreter and `grind` is compiled into Lean. On small or saturation-heavy problems (`Assoc6`, `Deep200`), `grind`'s native speed wins or ties.
- The generated files set `linter.unusedVariables false`. Otherwise the linter's warnings about unused hypotheses (about 0.7 s for 400 of them) would swamp the measurement.
