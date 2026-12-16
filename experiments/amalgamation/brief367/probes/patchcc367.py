"""Builds cc367.py from direct366/cc4.py (one-hot F lineage, independent of ex47/ex367) by exact string patches,
each anchor asserted to occur exactly once.  New columns (SAT = a model in which ...):
  CYd  the rows carry a nonempty successor-closed S lying entirely above one atom t (a cycle of depth < k)
       UNSAT = MaxDepth: every cycle has meet bot (at k = 3 with Lean depth-1: no depth-2 cycle, DepthTwo(3))
  CBy  the rows carry a nonempty successor-closed S such that no height-k bridge (F(bot,r) = bot, F(r,top) = top) lies
       below the landing of any row of S                     UNSAT = CycleBridge(k)
  CBm  mutant of CBy with bridges of height k+1
Replay (brute force, from the decoded F): CYd: for some atom t the successor-core of the rows above t is nonempty;
CBy/CBm: the successor-core of the rows whose landing carries no bridge of that height is nonempty."""
src = open('/home/user/mordor/experiments/amalgamation/direct366/cc4.py').read()

def rep(old, new):
    global src
    assert src.count(old) == 1, ('anchor count', src.count(old), old[:80])
    src = src.replace(old, new)

rep('"""§34.3z³⁶⁶: cc4.py', '"""brief367: cc367.py = cc4.py + columns CYd, CBy, CBm (patchcc367.py).\n§34.3z³⁶⁶: cc4.py')
rep("print('k', k, 'cols', COLS, 'world', WORLD, 'corpus', rest, 'part', part, '| SAT of CC refutes CycCover; CY = a cycle exists', flush=True)",
    "print('k', k, 'cols', COLS, 'world', WORLD, 'WORLD PARTS', WORLD.split('+'), 'corpus', rest, 'part', part, 'only', ONLY, '| CY: SAT = a cycle exists; CYd: SAT = a cycle above an atom (MaxDepth fails); CBy: SAT = a cycle with no height-k bridge on its own lines (CycleBridge fails); CBm: same, height k+1 (mutant)', flush=True)")
rep("""    if col in ('CC', 'CCt'):
        for s0 in range(n):
            if h[s0] != k - 1: continue""",
"""    if col == 'CYd':
        atoms = [t for t in range(n) if h[t] == 1]
        add([v('At', t) for t in atoms])
        for t in atoms:
            for q in rowsk:
                if not le[t][q]: add([-v('At', t), -Sm(q)])
    if col in ('CBy', 'CBm'):
        hb = k if col == 'CBy' else k + 1
        for c in rowsk:
            for z in lows:
                for r in range(n):
                    if h[r] == hb and le[r][z]: add([-Sm(c), -LAND(c, z), -f(0, r, 0), -f(r, top, top)])
    if col in ('CC', 'CCt'):
        for s0 in range(n):
            if h[s0] != k - 1: continue""")
rep("""    assert core(Xs), 'cycle'
""", """    assert core(Xs), 'cycle'
    if col == 'CYd':
        assert any(core([q for q in Xs if le[t][q]]) for t in range(n) if h[t] == 1), 'cycle above an atom'
    if col in ('CBy', 'CBm'):
        hb = k if col == 'CBy' else k + 1
        br = [r for r in range(n) if h[r] == hb and F[0][r] == 0 and F[r][top] == top]
        assert core([c for c in Xs if not any(le[r][lam(c)] for r in br)]), 'bridge-free cycle'
""")
rep("if models: json.dump(models, open('cc2_'", "if models: json.dump(models, open('cc367_'")
open('/home/user/mordor/experiments/amalgamation/brief367/probes/cc367.py', 'w').write(src)
print('patched OK')
