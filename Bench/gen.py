#!/usr/bin/env python3
"""Generate the benchmark problems in Bench/problems/, one file per (problem, tactic).

Each problem targets one part of egrind's design; `sorry` variants give the baseline
(parsing, elaboration and imports) to subtract. Run via Bench/run.sh.
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "problems")

def chain(n):
    """Union-find + signature table: n chained equations under 4 nested applications."""
    xs = " ".join(f"x{i}" for i in range(n + 1))
    hyps = " ".join(f"(h{i} : x{i} = x{i+1})" for i in range(n))
    stmt = (f"(f : Nat → Nat) ({xs} : Nat) {hyps} :\n"
            f"    f (f (f (f x0))) = f (f (f (f x{n})))")
    return stmt, "", ""

def deep(n):
    """Congruence propagation: one equation at the bottom of an n-deep term."""
    lhs, rhs = "a", "b"
    for _ in range(n):
        lhs, rhs = f"f ({lhs})", f"f ({rhs})"
    return f"(f : Nat → Nat) (a b : Nat) (h : a = b) :\n    {lhs} = {rhs}", "", ""

def commute(n):
    """Many rounds over a large graph (inverted path index): bubble f's past g's, with n
    decoy terms that also match the rule."""
    cs = " ".join(f"c{i}" for i in range(n))
    hyps = " ".join(f"(e{i} : f (g (h c{i})) = k c{i})" for i in range(n))
    stmt = (f"(f g h k : Nat → Nat) (a {cs} : Nat) {hyps}\n"
            f"    (comm : ∀ x, f (g x) = g (f x)) :\n"
            f"    f (f (f (f (g (g (g (g a))))))) = g (g (g (g (f (f (f (f a)))))))")
    return stmt, "", "[comm]"

def rules(n):
    """Many rules with a shared root symbol (code trees): n rules on `op`, one useful."""
    rs = " ".join(f"(r{i} : ∀ x y, op (op x y) (k{i} x) = op x y)" for i in range(n))
    ks = " ".join(f"(k{i} : Nat → Nat)" for i in range(n))
    stmt = (f"(op : Nat → Nat → Nat) {ks} (a b c : Nat) {rs}\n"
            f"    (useful : ∀ x y, op (op x y) c = op y x) :\n"
            f"    op (op (op a b) c) c = op (op b a) c")
    return stmt, "", "[useful]"

def assoc(n):
    """Equality saturation: re-associate a product of n atoms with `assoc`."""
    atoms = [f"a{i}" for i in range(n)]
    left = atoms[0]
    for x in atoms[1:]:
        left = f"m ({left}) {x}"
    right = atoms[-1]
    for x in reversed(atoms[:-1]):
        right = f"m {x} ({right})"
    stmt = (f"(m : Nat → Nat → Nat) ({' '.join(atoms)} : Nat)\n"
            f"    (assoc : ∀ x y z, m (m x y) z = m x (m y z)) :\n    {left} = {right}")
    return stmt, "", "[assoc]"

PROBLEMS = {
    "Chain1000": chain(1000),
    "Chain4000": chain(4000),
    "Deep200": deep(200),
    "Commute400": commute(400),
    "Rules40": rules(40),
    "Assoc6": assoc(6),
}

def main():
    os.makedirs(OUT, exist_ok=True)
    for name, (stmt, _, _) in PROBLEMS.items():
        for tac in ["egrind", "grind", "sorry"]:
            body = tac
            src = (f"import EGrind\n\nset_option maxRecDepth 10000\nset_option linter.unusedVariables false\n\n"
                   f"theorem bench {stmt} := by\n  {body}\n")
            with open(os.path.join(OUT, f"{name}_{tac}.lean"), "w") as f:
                f.write(src)

if __name__ == "__main__":
    main()
