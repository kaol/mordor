"""Builds ex367.py from direct366/ex47.py by exact string patches; every anchor must occur exactly once (asserted),
so a patch cannot be silently skipped.  New columns (world = flags as in ex47; with HU2 alone the world is HU_2 only):
  NCCd  SAT = a nonempty successor-closed S of height-k rows q < lam_q (NCCr relation) lying entirely above some atom t
        (so its meet is not bot: a cycle of depth < k).                      UNSAT on a corpus = MaxDepth(k) holds there
  CBy   SAT = a nonempty successor-closed S (NCCr relation) such that NO height-k bridge r (F(bot,r) = bot, F(r,top) = top)
        lies below the landing lam_c of any c in S.               UNSAT = CycleBridge(k): every cycle carries a height-k
        bridge on one of its OWN lines (stronger than BridgeLand, which allows the landing of any row)
  CBm   mutant of CBy: the same with bridges of height k+1 (nearest refuted relative: s366_hubk, HU_2 + no height-(k+1)
        bridge admits a cycle)
Every SAT model of these columns is replayed in the tester (S recomputed as successor-closed from the decoded F)."""
src = open('/home/user/mordor/experiments/amalgamation/direct366/ex47.py').read()

def rep(old, new):
    global src
    assert src.count(old) == 1, ('anchor count', src.count(old), old[:80])
    src = src.replace(old, new)

rep('"""§34.3z³⁶⁶: ex47.py', '"""brief367: ex367.py = ex47.py + columns NCCd, CBy, CBm (see patch367.py); prints the parsed flags.\n§34.3z³⁶⁶: ex47.py')
rep("print('k', k, 'cols', COLS, 'corpus', rest, 'nodf' if NODF else '', BR, 'part', part, flush=True)",
    "print('k', k, 'cols', COLS, 'corpus', rest, 'nodf' if NODF else '', BR, 'part', part, 'WORLD FLAGS PARSED', sorted(ABL), 'noworld' if NOW else '', flush=True)\n"
    "SEM = {'NCCr': 'SAT = a cycle (succ-closed S) of height-k rows q < lam_q exists', 'NCCd': 'SAT = such a cycle lies above an atom (meet != bot): MaxDepth fails',"
    " 'CBy': 'SAT = such a cycle with no height-k bridge below any of its own landings: CycleBridge fails', 'CBm': 'SAT = such a cycle with no height-(k+1) bridge below its landings (mutant)'}\n"
    "for c_ in COLS: print('  column', c_, '|', SEM.get(c_, 'see docstring'), flush=True)")
rep("'NCCn', 'NCCc', 'NCCt', 'SK', 'SKm', 'SKs', 'SKr', 'SKf'), ('unknown column', col)",
    "'NCCn', 'NCCc', 'NCCt', 'NCCd', 'CBy', 'CBm', 'SK', 'SKm', 'SKs', 'SKr', 'SKf'), ('unknown column', col)")
rep("        if col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCrH', 'NCCrA', 'NCCn', 'NCCc', 'NCCt'):\n            mut = {'NCC': False, 'NCCm': True, 'NCCa': 'a', 'NCCr': 'r', 'NCCrH': 'r', 'NCCrA': 'r', 'NCCn': 'r', 'NCCc': 'r', 'NCCt': False}[col]; Sm = lambda q: v('S', col, q)",
    "        if col in ('NCC', 'NCCm', 'NCCa', 'NCCr', 'NCCrH', 'NCCrA', 'NCCn', 'NCCc', 'NCCt', 'NCCd', 'CBy', 'CBm'):\n            mut = {'NCC': False, 'NCCm': True, 'NCCa': 'a', 'NCCr': 'r', 'NCCrH': 'r', 'NCCrA': 'r', 'NCCn': 'r', 'NCCc': 'r', 'NCCt': False, 'NCCd': 'r', 'CBy': 'r', 'CBm': 'r'}[col]; Sm = lambda q: v('S', col, q)\n"
    "            if col == 'NCCd':\n"
    "                atoms = [t for t in range(n) if h[t] == 1]\n"
    "                add([-s] + [v('At', col, t) for t in atoms])\n"
    "                for t in atoms:\n"
    "                    for q in on:\n"
    "                        if not le[t][q]: add([-s, -v('At', col, t), -Sm(q)])\n"
    "            if col in ('CBy', 'CBm'):\n"
    "                hb = k if col == 'CBy' else k + 1\n"
    "                for c in on:\n"
    "                    for z in lowz:\n"
    "                        if not (le[c][z] and z != c): continue\n"
    "                        for r in range(n):\n"
    "                            if h[r] == hb and le[r][z]: add([-s, -Sm(c), -v('LD', c, z), -pre(0, r), -P(r, top, top)])")
rep("        if col in ('NCCr', 'NCCrH', 'NCCrA'): assert cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]), 'cycle replay r'",
    "        if col in ('NCCr', 'NCCrH', 'NCCrA'): assert cyc(False, [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]), 'cycle replay r'\n"
    "        if col in ('NCCd', 'CBy', 'CBm'):\n"
    "            Ssol = [q for q in on if v('S', col, q) in val]; assert Ssol, 'S empty'\n"
    "            rowsr = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]\n"
    "            assert all(q in rowsr and any(edge(q, e) for e in Ssol) for q in Ssol), 'S succ-closed replay'\n"
    "            if col == 'NCCd':\n"
    "                mt = Ssol[0]\n"
    "                for q in Ssol: mt = L.meet[mt][q]\n"
    "                assert mt != 0, 'meet replay'\n"
    "            else:\n"
    "                hb = k if col == 'CBy' else k + 1\n"
    "                assert not any(h[r] == hb and F[0][r] == 0 and F[r][top] == top and le[r][lam(c)] for c in Ssol for r in range(n)), 'bridge-on-line replay'\n"
    "            out.append((col, 'SAT', dict(F=F, cycle=sorted(Ssol), lam=[lam(q) for q in sorted(Ssol)], meet=None, hmeet=None, X=Xs, sinks=sinks, good=[])))\n"
    "            continue")
open('/home/user/mordor/experiments/amalgamation/brief367/probes/ex367.py', 'w').write(src)
print('patched OK')
src = open('/home/user/mordor/experiments/amalgamation/brief367/probes/ex367.py').read()
rep("if models: json.dump(models, open('ex47_'", "if models: json.dump(models, open('ex367_'")
open('/home/user/mordor/experiments/amalgamation/brief367/probes/ex367.py', 'w').write(src)
print('patched dump name OK')
# --- flag HX<digits>: HT-up (no F(x,y) <= x at a high y >= x) at every x whose height is one of the digits ---
src = open('/home/user/mordor/experiments/amalgamation/brief367/probes/ex367.py').read()
rep("a[:2] in ('TK', 'AH', 'HT', 'HU', 'NB', 'TO', 'TA', 'TB', 'TL', 'TH', 'LF', 'LG', 'BH', 'BK', 'BJ', 'BL')); rest = [a for a in rest if a not in ('noworld', 'noNT', 'noTop', 'onlyZT', 'tight1', 'tightk') and a[:2] not in ('TK', 'AH', 'HT', 'HU', 'NB', 'TO', 'TA', 'TB', 'TL', 'TH', 'LF', 'LG', 'BH', 'BK', 'BJ', 'BL')]",
    "a[:2] in ('TK', 'AH', 'HT', 'HU', 'HX', 'NB', 'TO', 'TA', 'TB', 'TL', 'TH', 'LF', 'LG', 'BH', 'BK', 'BJ', 'BL')); rest = [a for a in rest if a not in ('noworld', 'noNT', 'noTop', 'onlyZT', 'tight1', 'tightk') and a[:2] not in ('TK', 'AH', 'HT', 'HU', 'HX', 'NB', 'TO', 'TA', 'TB', 'TL', 'TH', 'LF', 'LG', 'BH', 'BK', 'BJ', 'BL')]")
rep("        for a in [a for a in ABL if a[:2] == 'NB']:",
    "        for a in [a for a in ABL if a[:2] == 'HX']:   # HT-up at every x with h x in the listed digits\n"
    "            hs = set(int(ch) for ch in a[2:])\n"
    "            for x in range(n):\n"
    "                if h[x] not in hs: continue\n"
    "                for y in range(n):\n"
    "                    if h[y] >= k + 2 and le[x][y]: add([-pre(x, y)])\n"
    "        for a in [a for a in ABL if a[:2] == 'NB']:")
rep("        if ABL and all(a[:2] in ('HU', 'NB') for a in ABL): return", "        if ABL and all(a[:2] in ('HU', 'HX', 'NB') for a in ABL): return")
rep("            if a0[:2] == 'NB': assert", "            if a0[:2] == 'HX': assert not any(le[x][y] and le[F[x][y]][x] for x in range(n) if h[x] in set(int(ch) for ch in a0[2:]) for y in hi), 'HX replay'\n            if a0[:2] == 'NB': assert")
open('/home/user/mordor/experiments/amalgamation/brief367/probes/ex367.py', 'w').write(src)
print('patched HX OK')
