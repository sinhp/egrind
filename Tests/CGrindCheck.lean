/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import EGrind

/-! `cgrind` (choice-free `grind`: `egrind` plus `ext`/`funext`) and `←` rules. -/

/-- Equality of functions needs `funext`: `egrind` cannot, `cgrind` can, with only
`Quot.sound`. -/
theorem funext_example (f g h : Nat → Nat) (hgh : ∀ x, g x = h x) :
    (fun x => f (g x)) = (fun x => f (h x)) := by
  cgrind

/-- info: 'funext_example' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms funext_example

/-- A rule used right to left with `←`. -/
theorem rev_example (m : Nat → Nat → Nat) (a b c : Nat)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z)) :
    m a (m b c) = m (m a b) c := by
  egrind [← assoc]

/-- info: 'rev_example' does not depend on any axioms -/
#guard_msgs in
#print axioms rev_example

structure Pt where
  x : Nat
  y : Nat

/-- Projections of constructors are unfolded in the E-graph, by `rfl`. -/
theorem proj_example (f : Nat → Nat) (a b : Nat) (h : a = b) :
    f ({ x := a, y := 0 } : Pt).x = f b := by
  egrind

/-- info: 'proj_example' does not depend on any axioms -/
#guard_msgs in
#print axioms proj_example
