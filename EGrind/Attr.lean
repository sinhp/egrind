/-
Copyright (c) 2026 Sina Hazratpour. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Sina Hazratpour
-/
import Lean

open Lean

namespace EGrind

/-- Global lemmas tagged `@[egrind]`; `egrind` uses them as rewrite rules. -/
initialize egrindExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => if s.contains n then s else s.push n
    initial := #[]
  }

initialize registerBuiltinAttribute {
  name := `egrind
  descr := "equational lemma used by the `egrind` tactic"
  add := fun decl _ kind => egrindExt.add decl kind
}

end EGrind
