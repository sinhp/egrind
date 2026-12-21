/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Lean

/-! `timed tac` runs `tac` and logs how long it took. -/

open Lean Elab Tactic

/-- Run a tactic and log its running time. -/
elab "timed " tac:tactic : tactic => do
  let t₀ ← IO.monoNanosNow
  evalTactic tac
  let t₁ ← IO.monoNanosNow
  logInfo m!"{tac}: {(t₁ - t₀) / 1000} μs"
