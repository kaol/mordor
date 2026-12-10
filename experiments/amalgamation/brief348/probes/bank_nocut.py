# Bank replay (exact per banked model): NoCutPhiCert (lead) and NoCutPhiCertB (mutant), NoDip, NoCut, at every k >= 2 with W(k) ∧ DiagFree(k).
import sys, json, glob, collections, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf import C
import separator_stages as ss
T = collections.Counter()
for f in sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json')):
    try: M = json.load(open(f))
    except Exception: continue
    Ms = M if isinstance(M, list) else [M]
    for M in Ms:
        if not isinstance(M, dict) or 'sets' not in M or 'F' not in M: continue
        try: L = ss.Lat(M['sets'])
        except Exception: continue
        for k in range(2, L.height - 1):
            try: c = C(M['sets'], M['F'], k, L)
            except Exception: continue
            if not (c.world() and c.diagfree()): continue
            on = c.ontime(); kk = 'k%d' % k; T[kk, 'W(k) models'] += 1
            if any(c.aGood(q) or c.dip(q) for q in on): continue
            T[kk, 'no rise/dip'] += 1
            cut = False
            for w in range(c.n):
                if w == c.top or c.h[w] < k + 2: continue
                if not all(c.le[c.F[x][w]][w] for x in c.R[k] if c.le[x][w]): continue
                dom = [x for x in range(c.n) if c.le[x][w]]
                Gl = [[L.meet[c.F[x][y]][w] if (c.le[x][w] and c.le[y][w]) else 0 for y in range(c.n)] for x in range(c.n)]
                if any(c.h[z] >= k + 1 for z in c.stages(Gl, dom, w, c.bot, k)[k]): cut = True; break
            if cut: T[kk, 'has cut'] += 1; continue
            T[kk, 'no-cut world (hypothesis models)'] += 1
            pc = [q for q in on if c.land(q)[1] is not None and c.Phi(q, c.land(q)[1]) == q]
            if not pc: T[kk, 'LEAD NoCutPhiCert FAILS'] += 1; print('LEAD FAILS', f)
            if not [q for q in pc if c.full(q)]: T[kk, 'mutant NoCutPhiCertB fails'] += 1; print('  mutant fails', os.path.basename(f), 'n', c.n, 'H', L.height)
print(dict(sorted(T.items())))
