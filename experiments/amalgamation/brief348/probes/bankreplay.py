# Brief run 39, probe step 1: bank replay (no search). Every banked model (bank/*.json, read-only), every level k with
# W(k) and DiagFree(k); evaluates DIP, DIPm, clean-cut existence, strong-cut existence, ReduceK, ResGood, and the
# restriction-step sanity at every clean cut. Samples of the bank only: NOT evidence, a pre-filter.
import sys, json, glob, collections, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf import C
import separator_stages as ss
T = collections.Counter(); rows = []
files = sorted(f for f in glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json') if not f.endswith('index.json'))
for f in files:
    M = json.load(open(f)); Ms = M if isinstance(M, list) else [M]
    for mi, m in enumerate(Ms):
        if 'sets' not in m or 'F' not in m: continue
        L = ss.Lat(m['sets'])
        for k in range(1, L.height - 1):
            c = C(m['sets'], m['F'], k, L)
            if not c.world(): continue
            df = c.diagfree()
            key = ('k%d' % k, 'df' if df else 'nodf')
            T[key + ('models',)] += 1
            dip, dipm = c.DIP(), c.DIPm(); cu = c.cuts(); sc = c.scuts()
            rg = any(c.good(g) for g in c.R[k] if g != c.top and c.h[g] >= k)
            T[key + ('DIP fails',)] += not dip; T[key + ('DIPm fails',)] += not dipm
            T[key + ('no clean cut',)] += not cu; T[key + ('no strong cut',)] += not sc
            T[key + ('ReduceK fails',)] += not (dip or cu); T[key + ('ReduceK-strong fails',)] += not (dip or sc)
            T[key + ('ResGood fails',)] += not rg
            for w in cu:
                inc, wor, hasg, tr = c.restrict_check(w)
                T[('step', 'inclusion ok' if inc else 'INCLUSION FAILS')] += 1
                T[('step', 'world ok' if wor else 'WORLD FAILS')] += 1
                T[('step', 'transfer ok' if tr else 'TRANSFER FAILS')] += 1
                T[('step', 'restriction has good' if hasg else 'restriction has NO good')] += 1
            rows.append(dict(file=os.path.basename(f), mi=mi, k=k, df=df, n=c.n, H=c.H, DIP=dip, DIPm=dipm,
                             cuts=len(cu), scuts=len(sc), RG=rg))
for kk in sorted(T, key=str): print(T[kk], kk)
json.dump(rows, open('bankreplay_rows.json', 'w'))
