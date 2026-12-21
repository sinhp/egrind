/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Lean

/-! `timed tac` runs `tac` and logs how long it took: wall-clock time, and heartbeats.

Heartbeats count Lean's small memory allocations. They measure work done, not time, so they
are the same on every machine and unaffected by other work running in parallel. They are
reported in thousands, the unit of `maxHeartbeats` (and of Mathlib's `count_heartbeats`). -/

open Lean Elab Tactic

/-- Run a tactic and log its wall-clock time and heartbeats. -/
elab "timed " tac:tactic : tactic => do
  let h₀ ← IO.getNumHeartbeats
  let t₀ ← IO.monoNanosNow
  evalTactic tac
  let t₁ ← IO.monoNanosNow
  let h₁ ← IO.getNumHeartbeats
  logInfo m!"{tac}: {(t₁ - t₀) / 1000} μs, {(h₁ - h₀) / 1000} heartbeats"
