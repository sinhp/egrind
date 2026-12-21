# egrind

A Lean 4 tactic for equational goals that adds **no axioms**.

*Author: Sina Hazratpour*

In Mathlib, even `F ⋙ F` and `Iso.refl X` depend on `propext`, `Classical.choice` and `Quot.sound`. The mathematics doesn't need them. They come from `grind`, which proves the proof fields. With `egrind` proving those fields instead, the same definitions depend on no axioms.

Results on Mathlib `v4.37.1`, in [`MathlibTest/`](MathlibTest/), each checked with `#guard_msgs`:

| Proof fields of `twice` / `isoRefl` proved by | Axioms |
|---|---|
| Mathlib as is (`F ⋙ F`, `Iso.refl`) | `propext`, `Classical.choice`, `Quot.sound` |
| `cat_disch`, `grind` backend | `propext`, `Classical.choice`, `Quot.sound` |
| `cat_disch`, Aesop backend | `propext` |
| `cat_disch`, `egrind` backend | **none** |

## Usage

```lean
import EGrind.Mathlib

set_option egrind.category true

-- Give only the data; `cat_disch` now proves the proof fields with `egrind`.
def comp (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)

/-- info: 'comp' does not depend on any axioms -/
#guard_msgs in
#print axioms comp
```

- `egrind [h₁, …]` proves `lhs = rhs` from local equations, the listed rules (which may be quantified) and every lemma tagged `@[egrind]`.
- [`EGrind.Mathlib`](EGrind/Mathlib.lean) tags `id_comp`, `comp_id`, `map_id`, `map_comp` (both directions) and `Iso.hom_inv_id`/`inv_hom_id`.
- [`Tests/AxiomCheck.lean`](Tests/AxiomCheck.lean) uses the same setup without Mathlib. More examples are in [`Showcase.lean`](MathlibTest/MathlibCheck/Showcase.lean).

## Why it matters

Lean has one global `Classical.choice`. Excluded middle, unique choice and countable choice all go through it, so `#print axioms` is the only way to tell constructive work from classical work. When `cat_disch` ran Aesop, basic category theory stayed close to constructive. Now that it runs `grind`, all of it is classical, and that has a cost:

- **The axiom list says nothing.** Every definition built on functor composition reports `Classical.choice`.
- **Linters can't help.** The choice is in Mathlib's own category library, which you have to import.
- **The workarounds are bad.** You can turn `grind` off in `Category.Basic`, but that still leaves `propext`. Otherwise you leave Mathlib, or Lean.

You should not have to leave Mathlib to find out whether composing two functors is constructive.

`grind` brings in choice because it is classical by design. It proves every goal by contradiction (`Classical.byContradiction`), even `a = a`. It splits cases with excluded middle, and it uses `propext` to rewrite propositions to `True`/`False`. (Cantor's diagonal argument, by contrast, depends on no axioms: it proves a negation, which is constructive, rather than arguing by contradiction.)

## How it works

The design follows the standard SMT literature:

- **Congruence closure** (Downey–Sethi–Tarjan; Nieuwenhuis–Oliveras 2007). Terms are hash-consed, and classes are merged by union by size. A signature table and use-lists keep closure incremental.
- **Proof forest with lazy explanations** (Nieuwenhuis–Oliveras). Each merge records its reason, either an equation or a congruence. A proof term is built only for the path that closes the goal, using only `Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`, `congrFun` and `congr`.
- **E-matching** (de Moura–Bjørner 2007). Each rule pattern is compiled to instructions for a small matching machine. All rules with the same root symbol share one **code tree**, so common prefixes are matched once. After the first round, an **inverted path index** maps each class merge to the root terms whose matches it can affect, and only those are matched again. With fewer than 64 candidates, it re-matches them all, because that is cheaper. Each rule instance is added only once. Its left side joins the matched term through congruence, so matching needs no proofs of its own.
- **Early stop**: saturation ends as soon as `lhs` and `rhs` meet.

No proof by contradiction, no case splits, no `propext`, `funext` or `Quot.sound`.

**Speed.** On larger equational problems `egrind` is faster than `grind`. For example, on 4000 chained equations it takes 59 ms where `grind` takes 1.7 s. On small saturation problems `grind`, which runs as native code, wins. See [`Bench/`](Bench/) for the problems, the numbers and the script that reproduces them.

## Limitations

- It proves equality goals only. It has no arithmetic and no `HEq` or `eqToHom` reasoning.
- Rules are used left to right only, and conditional rules are not supported.
- It keeps new proofs free of axioms. It does not remove axioms that existing Mathlib definitions already depend on.
- If `egrind` fails, Lean quietly falls back to Mathlib's own `cat_disch` (Aesop or `grind`). Check the result with `#print axioms`.
- Lean reuses an earlier auxiliary proof of the same statement in the same file, so axioms can leak between definitions. That is why each approach in `MathlibTest/` has its own module.

## Building

```sh
lake build && lake env lean Tests/AxiomCheck.lean   # library + mini test
cd MathlibTest && lake exe cache get && lake build  # Mathlib comparison
```

`EGrind/Mathlib.lean` needs Mathlib, so open `MathlibTest/` in your editor to work on it.

## Roadmap

- `←` and conditional rules
- `HEq` support
- An explicit fallback chain in `cat_disch`: `egrind`, then Aesop
