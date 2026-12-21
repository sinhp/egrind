/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import EGrind.Basic
import EGrind.CGrind

open Lean Elab Tactic

register_option egrind.category : Bool := {
  defValue := false
  descr := "make `cat_disch` discharge category-theory proof obligations with `egrind`"
}

register_option egrind.funext : Bool := {
  defValue := false
  descr := "let `egrind_cat` fall back to `cgrind`, which may use `funext` (`Quot.sound`)"
}

/-- Discharger for category-theory proof fields: a backend for a `cat_disch`-style
default (Mathlib defines its own `cat_disch`, so this one has a distinct name).
With `set_option egrind.category true` it tries `rfl`, then `egrind` with the
`@[egrind]` lemmas, which adds no axioms. With `set_option egrind.funext true` as well,
it then tries `cgrind`, which may add `Quot.sound` but never `Classical.choice`.
Otherwise it only tries `rfl`. -/
syntax (name := egrindCat) "egrind_cat" : tactic

elab_rules : tactic
  | `(tactic| egrind_cat) => do
    if egrind.category.get (← getOptions) then
      if egrind.funext.get (← getOptions) then
        evalTactic (← `(tactic| first | (intros; rfl) | egrind | cgrind))
      else
        evalTactic (← `(tactic| first | (intros; rfl) | egrind))
    else
      evalTactic (← `(tactic| (intros; rfl)))
