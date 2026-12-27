#!/usr/bin/env python3
"""brief403 scan403.py: SAMPLES ONLY. Over stored model files, k = 2 models with a nonempty core: per minimal
successor-closed set S, print HU0/HU1 and the J-statistics of bf403 (p <= J, F(p,J) vs J, flatness, a(p), b(J))."""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf403 import M
files = sys.argv[1:]
seen = set()
for fn in files:
    try: d = json.load(open(fn))
    except Exception: continue
    ms = d if isinstance(d, list) else [d]
    for i, m in enumerate(ms):
        if not isinstance(m, dict) or 'F' not in m or 'sets' not in m or m.get('k', 2) != 2: continue
        key = (tuple(m['sets']), json.dumps(m['F']))
        if key in seen: continue
        seen.add(key)
        try: mm = M(m)
        except Exception as ex: print('skip', fn, i, ex); continue
        C = mm.core()
        if not C: continue
        hu0, hu1 = mm.HU(0), mm.HU(1)
        for S in mm.minimal_sets():
            st = mm.jstats(S)
            ats = [t for t in range(mm.n) if mm.h[t] == 1 and mm.le[t][st['J']]]
            pref = {t: mm.le[mm.F[t][st['J']]][st['J']] for t in ats}
            print(os.path.basename(fn), i, 'n', mm.n, 'HU0', hu0, 'HU1', hu1, 'u', mm.F[mm.bot][mm.top], 'S', S, 'J', st['J'], 'h', st['hJ'], 'p', st['p'], 'hp', st['hp'],
                  'p<=J', st['p_le_J'], 'Fbp', st['Fbp'], 'FpJ', st['FpJ'], 'JP0', st['JP0'], 'FpJ==J', st['FpJ'] == st['J'], 'a(p)', st['aP'], 'b(J)', st['bJ'], 'JinR2', st['JinR2'],
                  'Jpref_atoms', sum(pref.values()), '/', len(pref))
