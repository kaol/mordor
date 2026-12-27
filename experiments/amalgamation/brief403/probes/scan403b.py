#!/usr/bin/env python3
"""brief403 scan403b.py: SAMPLES ONLY. For stored k = 2 models with HU_1 and a nonempty core, per minimal successor-
closed set S (and per maximal one): J, p = F(bot,J), b(p), F(bot,b(p)), membership of p, J in R_1..R_3, the flat x with
J <= a(x), and the b-chain of column J."""
import json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf403 import M
seen = set()
for fn in sys.argv[1:]:
    try: d = json.load(open(fn))
    except Exception: continue
    for i, m in enumerate(d if isinstance(d, list) else [d]):
        if not isinstance(m, dict) or 'F' not in m or 'sets' not in m or m.get('k', 2) != 2: continue
        key = (tuple(m['sets']), json.dumps(m['F']))
        if key in seen: continue
        seen.add(key)
        try: mm = M(m)
        except Exception: continue
        if not mm.core() or not mm.HU(1): continue
        F = mm.F; bot = mm.bot; R = mm.R
        for S in mm.minimal_sets():
            J = mm.J(S); p = F[bot][J]; bp = mm.B[p]
            chain = [bot]
            while F[chain[-1]][J] != chain[-1]: chain.append(F[chain[-1]][J])
            flatx = [x for x in R[1] if mm.le[J][mm.A[x]]]
            print(os.path.basename(fn)[:34], 'S', S, 'J', J, 'top' if J == mm.top else '', 'p', p, 'Fbp', F[bot][p], 'b(p)', bp, 'F(bot,b p)', F[bot][bp],
                  'p in R1/R2', p in R[1], p in R[2], 'J in R2/R3', J in R[2], J in R[3], 'chainJ', chain, 'h', [mm.h[x] for x in chain],
                  'flat x with J<=a(x)', flatx[:6], 'a(bot)', mm.A[bot], 'top in R2', mm.top in R[2])
