#!/usr/bin/env python3
"""brief403 scan403c.py: SAMPLES ONLY. HT-ablation anatomy of JoinPost0 over stored k = 2 models with HU_0 and a core:
per minimal successor-closed S: JP0, p <= J, pin at column J (atom t <= J, F(t,J) <= t), pins at atoms <= p (any
high B >= t), pins at atoms <= J at columns B >= J, HU1."""
import json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf403 import M
seen = set(); cnt = {}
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
        F = mm.F; bot = mm.bot; le = mm.le; h = mm.h; n = mm.n
        pins = mm.HUfail(1)
        for S in mm.minimal_sets():
            J = mm.J(S); p = F[bot][J]
            jp0 = le[J][F[p][J]]
            pinJ = [t for (t, B) in pins if B == J]
            pinP = sorted({(t, B) for (t, B) in pins if le[t][p]})
            pinAboveJ = sorted({(t, B) for (t, B) in pins if le[J][B]})
            pinBelowJ = sorted({(t, B) for (t, B) in pins if le[t][J]})
            tag = ('JP0' if jp0 else 'notJP0', 'pinJ' if pinJ else 'nopinJ', 'pinAboveJ' if pinAboveJ else '-', 'pinP' if pinP else '-')
            cnt[tag] = cnt.get(tag, 0) + 1
            if not jp0 or True:
                print(os.path.basename(fn)[:36], 'HU1', not pins, 'S', S, 'J', J, 'h', h[J], 'p', p, 'hp', h[p], 'p<=J', le[p][J], 'FpJ', F[p][J], 'JP0', jp0,
                      'pinJ', pinJ, 'pins>=J', pinAboveJ[:4], 'pins<=p', pinP[:4], 'pins<=J', len(pinBelowJ), 'allpins', len(pins))
print('COUNTS', cnt)
