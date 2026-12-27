#!/usr/bin/env python3
"""brief403 scan403d.py: SAMPLES ONLY. Column-J b-chain (x0 = bot, x_{i+1} = F(x_i, J)) over every minimal cycle set of
every stored k = 2 model (bank/*.json, verdict401/m_*.json, brief401/runs/*/*.json): chain length to the first point
>= J (or to b(J) if none), ChainCross_2 / ChainCross_1, JoinPost0, J in R_2 / R_3, grouped by world (HU_1 / HU_0 only /
neither)."""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf403 import M
seen = set(); tab = {}; longest = {}
files = glob.glob('bank/*.json') + glob.glob('verdict401/m_*.json') + glob.glob('brief401/runs/*/*.json')
for fn in files:
    try: d = json.load(open(fn))
    except Exception: continue
    for m in (d if isinstance(d, list) else [d]):
        if not isinstance(m, dict) or 'F' not in m or 'sets' not in m or m.get('k', 2) != 2: continue
        key = (tuple(m['sets']), json.dumps(m['F']))
        if key in seen: continue
        seen.add(key)
        try: mm = M(m)
        except Exception: continue
        w = 'HU1' if mm.HU(1) else ('HU0' if mm.HU(0) else 'none')
        F = mm.F; le = mm.le
        for S in mm.minimal_sets():
            J = mm.J(S); ch = [0]
            while F[ch[-1]][J] != ch[-1]: ch.append(F[ch[-1]][J])
            cross = next((i for i, x in enumerate(ch) if le[J][x]), None)
            cc2 = all(x in mm.R[2] or le[J][x] for x in ch); cc1 = all(x in mm.R[1] or le[J][x] for x in ch)
            jp0 = le[J][F[F[0][J]][J]]
            k = (w, 'cross@%s' % cross, 'CC2' if cc2 else 'notCC2', 'CC1' if cc1 else 'notCC1', 'JP0' if jp0 else 'notJP0', 'J∈R2' if J in mm.R[2] else ('J∈R3' if J in mm.R[3] else 'J∉R3'))
            tab[k] = tab.get(k, 0) + 1
            if cross is not None and cross > longest.get(w, (0,))[0]: longest[w] = (cross, os.path.basename(fn), S, ch)
for k in sorted(tab): print(k, tab[k])
print('longest crossing index per world:', longest)
