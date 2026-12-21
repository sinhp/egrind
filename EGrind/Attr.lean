/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Lean

open Lean

namespace EGrind

/-- `@[egrind]` tags an equation `lhs = rhs` as a rewrite rule for `egrind`, used left to
right; `@[egrind ←]` uses it right to left. Tag both directions to use it both ways. -/
syntax (name := egrind) "egrind" ("← ")? : attr

/-- Global lemmas tagged `@[egrind]`, with `true` for `@[egrind ←]`. -/
initialize egrindExt : SimpleScopedEnvExtension (Name × Bool) (Array (Name × Bool)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => if s.contains n then s else s.push n
    initial := #[]
  }

initialize registerBuiltinAttribute {
  name := `egrind
  descr := "equational lemma used by the `egrind` tactic"
  add := fun decl stx kind => egrindExt.add (decl, !stx[1].isNone) kind
}

end EGrind
