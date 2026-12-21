import EGrind

set_option maxRecDepth 10000
set_option linter.unusedVariables false

theorem bench (m : Nat → Nat → Nat) (a0 a1 a2 a3 a4 a5 : Nat)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z)) :
    m (m (m (m (m (a0) a1) a2) a3) a4) a5 = m a0 (m a1 (m a2 (m a3 (m a4 (a5))))) := by
  egrind
