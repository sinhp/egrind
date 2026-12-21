# Benchmarks

`Bench/run.sh` generates the problems below (with [`gen.py`](gen.py)) and times `egrind` against `grind`. Run `Bench/run.sh --mathlib` to also time the category-theory goals in [`MathlibTest/Bench/`](../MathlibTest/Bench/).

Each time is the best of 3 wall-clock runs of the file, minus the best run of the same file with `sorry`. Measured on Lean `v4.37.1`, Apple Silicon:

| Problem | What it exercises | `egrind` | `grind` |
|---|---|---|---|
| `Chain1000` | 1000 chained equations under 4 nested applications: union-find, signature table | 24 ms | 128 ms |
| `Chain4000` | the same with 4000 equations: scaling | 59 ms | 1655 ms |
| `Commute400` | moving `f` past `g` (8 rounds) with 400 decoy terms that also match the rule: inverted path index | 23 ms | 97 ms |
| `Rules40` | 40 rules on one symbol, of which only one applies: code trees, head-symbol index | 7 ms | 25 ms |
| `Deep200` | one equation at the bottom of a term 200 levels deep: congruence propagation | 9 ms | 8 ms |
| `Assoc6` | re-associating a product of 6 atoms: equality saturation | 13 ms | 5 ms |
| `Category100` | 100 functor and isomorphism goals on Mathlib (`--mathlib`) | ~0 ms | 40 ms |

Notes:

- Wall time includes Lean's parallel checking of independent theorems. That is why `Category100` (100 small theorems) disappears into the baseline for `egrind`.
- `egrind` runs in Lean's interpreter and `grind` is compiled into Lean. On small or saturation-heavy problems (`Assoc6`, `Deep200`), `grind`'s native speed wins or ties.
- The generated files set `linter.unusedVariables false`. Otherwise the linter's warnings about unused hypotheses (about 0.7 s for 400 of them) would swamp the measurement.
