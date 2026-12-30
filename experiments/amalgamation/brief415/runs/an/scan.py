import sys, json, glob, os; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../probes'))
from m415 import *; from lr415 import *
seen = set()
for f in sys.argv[1:]:
    try: dd = json.load(open(f))
    except Exception: continue
    ds = dd if isinstance(dd, list) else [dd]
    for i, d in enumerate(ds):
        if not isinstance(d, dict) or 'F' not in d or not d.get('S') or 'sets' not in d: continue
        if d.get('k', 2) != 2: continue
        key = json.dumps([d['sets'], d['F'], sorted(d['S'])])
        if key in seen: continue
        seen.add(key)
        try:
            M = Model(d)
            if any(M.desc(q) is None for q in M.S): continue
            L = M.L
            if not all(L.h[q] == 2 and L.h[M.lam(q)] == 3 and L.le[q][M.lam(q)] for q in M.S) or not M.succ_ok(): continue
            J = M.Jv()
            w = dict(hu0=M.hu0(), ho=not M.ho_fails(), closed=M.closed(), jnt=J != L.top)
            if not all(w.values()): continue
            R = LR(M)
            print(os.path.relpath(f, '../../..'), i, 'n', L.n, 'S', M.S, 'J', J, 'BJ', M.bj(), 'JOut', not M.jout_fails(),
                  'low', sum(R.low.values()), '/', len(R.items), 'EY', R.ey(), 'ALLbad', R.allform(), 'EY_noS2', R.ey(use_s2=False), flush=True)
        except Exception as e:
            print('ERR', f, i, e)
