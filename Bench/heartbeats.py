#!/usr/bin/env python3
"""Count the heartbeats `egrind`, `cgrind` and `grind` use on each benchmark problem.

Heartbeats count Lean's small memory allocations: they measure work, not time, and are
the same on every machine, so one run suffices. Reported in thousands (the unit of
`maxHeartbeats`), summed over the tactic calls of a problem.

Usage: python3 Bench/heartbeats.py [--mathlib]   (after `lake build` and `Bench/gen.py`;
       --mathlib also counts Category100, which needs `cd MathlibTest && lake build`)
"""
import os, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

HB = """
open Lean Elab Tactic in
/-- Run a tactic and log the heartbeats it used. -/
elab "hb " tac:tactic : tactic => do
  let h₀ ← IO.getNumHeartbeats
  evalTactic tac
  let h₁ ← IO.getNumHeartbeats
  logInfo m!"hb: {h₁ - h₀}"
"""

def count(path, cwd, swap=None):
    """Sum of heartbeats (thousands) of the tactic calls in `path`, or None if it fails.
    With `swap = (a, b)`, tactic `a` is replaced by `b` first."""
    text = open(path).read()
    if swap:
        text = re.sub(rf"^(\s+){swap[0]}\b", rf"\1{swap[1]}", text, flags=re.M)
    lines = text.split("\n")
    last_import = max(i for i, l in enumerate(lines) if l.startswith("import "))
    out = []
    for i, l in enumerate(lines):
        out.append(re.sub(r"^(\s+)(egrind|cgrind|grind)\b", r"\1hb \2", l))
        if i == last_import:
            out.append(HB)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write("\n".join(out))
    try:
        r = subprocess.run(["lake", "env", "lean", f.name], cwd=cwd,
                           capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if re.search(r"error", r.stdout + r.stderr):
        return None
    return sum(int(n) for n in re.findall(r"hb: (\d+)", r.stdout)) / 1000

def cell(x):
    return "fails" if x is None else f"{x:,.0f}"

rows = []
probs = os.path.join(ROOT, "Bench", "problems")
for name in sorted({f.rsplit("_", 1)[0] for f in os.listdir(probs) if f.endswith(".lean")}):
    e = os.path.join(probs, f"{name}_egrind.lean")
    rows.append((name, count(e, ROOT), count(e, ROOT, ("egrind", "cgrind")),
                 count(os.path.join(probs, f"{name}_grind.lean"), ROOT)))
if "--mathlib" in sys.argv:
    mt = os.path.join(ROOT, "MathlibTest")
    e = os.path.join(mt, "Bench", "EGrind.lean")
    rows.append(("Category100", count(e, mt), count(e, mt, ("egrind", "cgrind")),
                 count(os.path.join(mt, "Bench", "Grind.lean"), mt)))

print("| Problem      |    egrind |    cgrind |     grind |")
print("|--------------|-----------|-----------|-----------|")
for name, e, c, g in rows:
    print(f"| {name:<12} | {cell(e):>9} | {cell(c):>9} | {cell(g):>9} |")
