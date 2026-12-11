"""Builds probes/gs.py from /home/user/mordor/experiments/amalgamation/direct355/ex4.py by anchored patches (each anchor
must match exactly once). New column:
  GS   SAT = a W(k) ∧ DiagFree(k) model in which some GOOD exit-up row c ∈ X has an out-edge c -> e (e ∈ X, e <= lam_c,
       lam_e != lam_c).  SAT refutes GoodIsSink ("every good member of X is a sink"); UNSAT everywhere would make
       SinkCert (C2) equivalent to ResGood.
Mutant on the same corpus: SKm (some sink of X is not good; EverySinkGood, refuted §353).
usage: python3 gs.py k COLS CORPUS... [part i n]"""
import os
src = open('/home/user/mordor/experiments/amalgamation/direct355/ex4.py').read()
def patch(s, old, new):
    assert s.count(old) == 1, ('anchor count', s.count(old), old[:60])
    return s.replace(old, new)
s = src
s = patch(s, '"""§34.3z³⁵⁵ (direct round): ex4.py', '"""Brief run 42 gs.py = ex4.py + column GS (SAT = some good member of X has an out-edge: refutes GoodIsSink).\n§34.3z³⁵⁵ (direct round): ex4.py')
s = patch(s, "sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))\n", "")
s = patch(s, "'SK', 'SKm', 'SKs', 'SKr', 'SKf'), ('unknown column', col)", "'SK', 'SKm', 'SKs', 'SKr', 'SKf', 'GS'), ('unknown column', col)")
s = patch(s, "        elif col in ('SKr', 'SKf'):\n",
          "        elif col == 'GS':\n"
          "            ts = []\n"
          "            for c in on:\n"
          "                for e in on:\n"
          "                    if e != c:\n"
          "                        t = v('GSw', c, e); iff_and(t, [v('X', c), v('GD', c), ED(c, e, False)]); ts.append(t)\n"
          "            add([-s] + ts)\n"
          "        elif col in ('SKr', 'SKf'):\n")
s = patch(s, "        if col == 'SKm': assert any(not good(c) for c in sinks)\n",
          "        if col == 'SKm': assert any(not good(c) for c in sinks)\n"
          "        if col == 'GS': assert any(good(c) and any(edge(c, e) for e in Xs) for c in Xs), 'GS replay'\n")
s = patch(s, "json.dump(models, open('ex2_'", "json.dump(models, open('gs_'")
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gs.py'), 'w').write(s)
print('wrote gs.py')
