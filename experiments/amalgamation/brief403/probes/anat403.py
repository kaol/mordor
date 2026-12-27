#!/usr/bin/env python3
"""brief403 anat403.py: SAMPLES ONLY. For stored k = 2 HU_0 models where JoinPost0 fails for a minimal cycle set S:
the pins (t, B) with t an atom <= p = F(bot,J), and where B sits: B <= J?, B on a row's descent?, which lines below B,
B >= W = F(p,J)?, B = J?  Also the atoms below p and whether J is F_t-prefixed."""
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
        if not mm.core() or not mm.HU(0): continue
        F = mm.F; le = mm.le; h = mm.h; n = mm.n; bot = mm.bot
        for S in mm.minimal_sets():
            J = mm.J(S); p = F[bot][J]; W = F[p][J]
            if le[J][W]: continue
            pins = [(t, B) for (t, B) in mm.HUfail(1) if h[t] == 1 and le[t][p]]
            descs = {c: mm.desc(c) for c in S}
            print(os.path.basename(fn)[:34], 'S', S, 'J', J, 'hJ', h[J], 'p', p, 'hp', h[p], 'W=F(p,J)', W, 'hW', h[W], 'lines', {c: mm.lam[c] for c in S},
                  'rows<=W', [c for c in S if le[c][W]], 'atoms<=p', [t for t in range(n) if h[t] == 1 and le[t][p]])
            for (t, B) in pins[:8]:
                print('      pin', (t, B), 'hB', h[B], 'B<=J', le[B][J], 'B>=J', le[J][B], 'lines<=B', [c for c in S if le[mm.lam[c]][B]], 'on desc of', [c for c in S if B in descs[c]],
                      'F(t,B)', F[t][B], 'B<=W', le[B][W], 'F(bot,B)', F[bot][B], 'rows>=t', [c for c in S if le[t][c]])
