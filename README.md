# egrind

A Lean 4 tactic for equational goals that adds **no axioms**.

*Author: Sina Hazratpour*

In Mathlib, even `F ⋙ F` (functor composition) and `Iso.refl X : X ≅ X` depend on `propext`, `Classical.choice` and `Quot.sound`. The mathematics doesn't need them. They come from `grind`, which proves the proof fields (e.g. functoriality properties) automatically. With `egrind` instead, the same definitions depend on no axioms. Its companion `cgrind` handles goals that need function extensionality: it may add `Quot.sound`, but never `Classical.choice`.

Results on Mathlib `v4.37.1`, in [`MathlibTest/`](MathlibTest/), each checked with `#guard_msgs`:

| Proof fields of `twice` / `isoRefl` proved by | Axioms |
|---|---|
| Mathlib as is (`F ⋙ F`, `Iso.refl`) | `propext`, `Classical.choice`, `Quot.sound` |
| `cat_disch`, `grind` backend | `propext`, `Classical.choice`, `Quot.sound` |
| `cat_disch`, `aesop` backend | `propext` |
| `cat_disch`, `egrind` backend | **none** |

| Functor category `C ⥤ D` | Axioms |
|---|---|
| Mathlib as is (`Functor.category`) | `propext`, `Classical.choice`, `Quot.sound` |
| `cat_disch`, `egrind` + `cgrind` backend | `Quot.sound` |

Lean has one global `Classical.choice`. Excluded middle, unique choice and countable choice all go through it, so `#print axioms` is the only way to tell constructive definitions/proofs from classical definitions/proofs. Before the adoption of `grind` in the category theory library, when `cat_disch` ran Aesop, basic category theory stayed close to constructive. Now that it runs `grind`, all of it is classical, and that has a cost:

- **The axiom list says nothing.** Every definition built on functor composition reports `Classical.choice`.
- **Linters can't help.** The choice is in Mathlib's own category library, which you have to import.
- **The workarounds are bad.** You can turn `grind` off in `Category.Basic`, but that still leaves `propext`. Otherwise you leave Mathlib, or Lean.

You should not have to leave Mathlib to find out whether composing two functors is constructive.

`grind` brings in choice because it is classical by design. It proves every goal by contradiction (`Classical.byContradiction`), even `a = a`. It splits cases with excluded middle, and it uses `propext` to rewrite propositions to `True`/`False`. (Cantor's diagonal argument, by contrast, depends on no axioms: it proves a negation, which is constructive, rather than arguing by contradiction.)

## Installation

`egrind` is a standalone Lake package; it is not part of Mathlib. Add it to your project's `lakefile.toml`:

```toml
[[require]]
name = "egrind"
git = "https://github.com/sinhp/egrind"
rev = "main"
```

Then run `lake update egrind`. Your project must use the same Lean version as `egrind`, which is `v4.37.1` (see [`lean-toolchain`](lean-toolchain)).

- `import EGrind` gives the `egrind` and `cgrind` tactics. It does not need Mathlib.
- `import EGrind.Mathlib` also connects `egrind` to Mathlib's category theory. For that, your project must also depend on Mathlib, at a version built for the same Lean (tested with Mathlib `v4.37.1`).

## Usage

In a project that depends on both `egrind` and Mathlib:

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

- `egrind [h₁, ← h₂, …]` proves `lhs = rhs` from local equations, the listed rules (which may be quantified; `←` uses one right to left) and every lemma tagged `@[egrind]` (or `@[egrind ←]`).
- It also reuses equations tagged `@[grind =]` (and `_=_`, `=_`), but only those that add no axiom the goal does not already depend on. So Mathlib's `IsIso.hom_inv_id`, whose only axiom is the `Classical.choice` behind `inv f`, can prove goals that mention `inv f`, but never goals that don't. Turn this off with `egrind.grindLemmas false`.
- It unfolds definitions by `rfl`: projections of structures (`{ app := f, .. }.app X`) and of definitions such as `F ⋙ G` and `𝟭 C`, so `(F ⋙ G).map f` meets `G.map (F.map f)`.
- [`EGrind.Mathlib`](EGrind/Mathlib.lean) tags `id_comp`, `comp_id`, `assoc` and `map_comp` (both directions), `map_id`, `Iso.hom_inv_id`/`inv_hom_id` and `NatTrans.naturality`.
- **Fallback.** If `egrind` cannot prove a goal, `cat_disch` falls back to Mathlib's own discharger (`grind` or Aesop), so every goal Mathlib proves is still proved. Set `egrind.category.logFallback true` to log each goal that falls back. That log lists exactly the proof obligations that still use classical reasoning:

  ```text
  egrind could not prove this goal; cat_disch falls back to grind:
    f ≫ inv f = 𝟙 X ∧ inv f ≫ f = 𝟙 Y
  ```

  See [`Fallback.lean`](MathlibTest/MathlibCheck/Fallback.lean).
- [`Tests/AxiomCheck.lean`](Tests/AxiomCheck.lean) uses the same setup without Mathlib. More examples are in [`Showcase.lean`](MathlibTest/MathlibCheck/Showcase.lean). One is Mathlib's `Functor.copyObj`, which conjugates a functor by isomorphisms. Its `map_comp` needs reassociation and cancellation, and Mathlib's version depends on `Classical.choice`. With `egrind` it depends on no axioms.

### `cgrind`: a choice-free `grind`

Some goals need more than equational reasoning. Two natural transformations are equal when their components are, and comparing components is function extensionality (`funext`), which Lean proves from `Quot.sound`. `egrind` refuses that axiom; `cgrind` allows it:

```lean
theorem ex (f g h : Nat → Nat) (hgh : ∀ x, g x = h x) :
    (fun x => f (g x)) = (fun x => f (h x)) := by
  cgrind   -- egrind fails here

/-- info: 'ex' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms ex
```

`cgrind [h₁, …]` runs `intros`, `dsimp only` and `ext`, then `egrind`, which may also reuse `@[grind]` equations whose only axioms are `propext` and `Quot.sound`. So `cgrind` may add those two axioms, but never `Classical.choice`. Like `egrind`, it never argues by contradiction and never splits cases.

With `set_option egrind.funext true`, `cat_disch` tries `egrind` first, then `cgrind`, before it falls back to Mathlib's own discharger. That is enough to build the functor category from data only:

```lean
set_option egrind.category true
set_option egrind.funext true

instance category : Category.{max u₁ v₂} (Fun C D) where
  Hom F G := NatTrans F G
  id := id         -- naturality proved by egrind
  comp := vcomp    -- naturality proved by egrind

/-- info: 'FunctorCat.category' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms FunctorCat.category
```

Mathlib's `Functor.category` depends on all three axioms: `grind` proves its `id_comp`, `comp_id` and `assoc` fields, and the `naturality` fields of `NatTrans.id` and `NatTrans.vcomp`. See [`CGrind.lean`](MathlibTest/MathlibCheck/CGrind.lean). On Mathlib's own `Functor/Category.lean`, `cgrind` proves all 25 `cat_disch` obligations without falling back to `grind`.

## How it works

The design follows the standard SMT literature:

- **Congruence closure** (Downey–Sethi–Tarjan; Nieuwenhuis–Oliveras 2007). Terms are hash-consed, and classes are merged by union by size. A signature table and use-lists keep closure incremental.
- **Proof forest with lazy explanations** (Nieuwenhuis–Oliveras). Each merge records its reason, either an equation or a congruence. A proof term is built only for the path that closes the goal, using only `Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`, `congrFun` and `congr`.
- **E-matching** (de Moura–Bjørner 2007). Each rule pattern is compiled to instructions for a small matching machine. All rules with the same root symbol share one **code tree**, so common prefixes are matched once. After the first round, an **inverted path index** maps each class merge to the root terms whose matches it can affect, and only those are matched again. With fewer than 64 candidates, it re-matches them all, because that is cheaper. Each rule instance is added only once. Its left side joins the matched term through congruence, so matching needs no proofs of its own.
- **Early stop**: saturation ends as soon as `lhs` and `rhs` meet.

- **Definitional unfolding.** Every term, implicit arguments included, is normalized by reducing projections of constructors and of definitions, and joined to its normal form by `rfl`. Normalizing implicit arguments matters, because congruence cannot join `F.map ((𝟭 C).map f)` and `F.map f` while their implicit objects differ. A matched rule instance whose left side differs from the matched term only in such arguments is joined to it by `rfl` too.

No proof by contradiction, no case splits, no `propext`, `funext` or `Quot.sound`: `egrind` adds no axiom its goal does not already depend on.

## Performance

The table counts the work each tactic does to prove a goal, in **heartbeats**: Lean's count of small memory allocations, the same measure `maxHeartbeats` limits. Unlike time, heartbeats are the same on every machine and unaffected by other work running in parallel.

How to read it:

- The first three columns are **thousands of heartbeats; lower is better** (less work).
- The ratio columns say **how many times more work `grind` does**. Above 1× means `egrind` (or `cgrind`) does less work than `grind`; higher is better.
- *fails* means the tactic did not prove the goal.

| Problem | `egrind` | `cgrind` | `grind` | `grind` / `egrind` | `grind` / `cgrind` |
|---|---|---|---|---|---|
| `F ⋙ F` (both proof fields) | 37 | 54 | 98 | 2.6× | 1.8× |
| `Iso.refl X : X ≅ X` (both proof fields) | 22 | 32 | 30 | 1.4× | 0.9× |
| `Chain1000` | 229 | 235 | 5,640 | 25× | 24× |
| `Chain4000` | 909 | 915 | 70,577 | 78× | 77× |
| `Commute400` | 308 | 313 | fails | | |
| `Rules40` | 14 | 19 | 1,312 | 94× | 69× |
| `Deep200` | 72 | 142 | 419 | 6× | 3× |
| `Assoc6` | 23 | 28 | 68 | 3× | 2.4× |
| `Category100` | 3,176 | 4,320 | 21,530 | 7× | 5× |

The problems:

- `F ⋙ F` and `Iso.refl X`: the proof fields of Mathlib's two definitions above ([`VsGrind/`](MathlibTest/MathlibCheck/VsGrind/)).
- `Chain1000`, `Chain4000`: a chain of 1000 or 4000 equations under nested functions.
- `Commute400`: moving `f` past `g` with a rule, among 400 decoy terms the rule also matches. `grind` gives up after 1000 rule instances.
- `Rules40`: 40 rules, of which only one applies.
- `Deep200`: one equation at the bottom of a term 200 levels deep.
- `Assoc6`: re-associating a product of 6 elements.
- `Category100`: 100 functor and isomorphism goals on Mathlib.

On average, `egrind` does about **10× less work** than `grind` (geometric mean of the ratios) and `cgrind` about **7× less**. `cgrind` costs a little more than `egrind` because it also runs `intros`, `dsimp only` and `ext`. On the tiny `Iso.refl` goals that overhead makes it slightly more expensive than `grind`.

**Wall-clock time.** Less work does not always mean less time. `egrind` runs in Lean's interpreter, while `grind` is compiled into Lean. On large problems `egrind` is also faster by the clock: on `Chain4000` it takes 93 ms where `grind` takes 1.7 s. On tiny goals, such as the proof fields above (a few milliseconds each), `grind` is faster by the clock.

[`Bench/`](Bench/) has the problems, all the timings, and the scripts that reproduce them (`Bench/heartbeats.py`, `Bench/run.sh`).

## Limitations

- It proves equality goals only. It has no arithmetic and no `HEq` or `eqToHom` reasoning.
- Conditional rules are not supported.
- It adds no axioms of its own. It does not remove axioms that existing Mathlib definitions already depend on: anything stated with Mathlib's `F ⋙ G` or `Functor.category` depends on `Classical.choice` through them.
- A goal that falls back to Mathlib's discharger gets that discharger's axioms. Use `egrind.category.logFallback` or `#print axioms` to find such goals.
- Lean reuses an earlier auxiliary proof of the same statement in the same file, so axioms can leak between definitions. That is why each approach in `MathlibTest/` has its own module.

## Building

```sh
lake build && lake env lean Tests/AxiomCheck.lean && lake env lean Tests/CGrindCheck.lean
cd MathlibTest && lake exe cache get && lake build  # Mathlib comparison
```

`EGrind/Mathlib.lean` needs Mathlib, so open `MathlibTest/` in your editor to work on it.

## Roadmap

- Conditional rules
- `HEq` support
