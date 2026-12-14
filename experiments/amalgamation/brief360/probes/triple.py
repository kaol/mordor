"""brief run 43, triple.py — on STORED cycle models (no SAT): the runs of equal consecutive edge meets e_i = c_i ^ c_{i+1}
(a run of length r = an element below r+1 consecutive rows) and the HT status (threshold k+2) of each run's element.
Question: does every stored model with HT at the meet have an HT-violating edge meet of run length >= 2 (below >= 3
consecutive rows)?   usage: python3 triple.py MODELS.json ..."""
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
C = collections.Counter()
for fn in sys.argv[1:]:
    for md in json.load(open(fn)):
        L = ss.Lat(md['sets']); F = md['F']; k = md['k']; h = L.rank; le = L.le; n = L.n; cyc = md['cycle']; m = len(cyc)
        if md.get('col') in ('M2', 'Em2', 'LH2', 'G2', 'AbsMCc2'): continue
        s = cyc[0]
        for c in cyc: s = L.meet[s][c]
        HT = lambda t: not any(le[F[t][B]][t] for B in range(n) if h[B] >= k + 2)
        if not HT(s): C['HT fails at meet (skipped)'] += 1; continue
        e = [L.meet[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
        runs = collections.Counter()
        for x in set(e):
            # longest cyclic run of x in e
            best = 0
            for i in range(m):
                r = 0
                while r < m and e[(i + r) % m] == x: r += 1
                best = max(best, r)
            runs[x] = best
        bad = [(x, runs[x], h[x]) for x in runs if not HT(x)]
        C['models'] += 1
        C['some violator with run>=2'] += any(r >= 2 for _, r, _ in bad)
        C['all violators run>=2'] += bool(bad) and all(r >= 2 for _, r, _ in bad)
        C['no edge-meet violator'] += not bad
        C['has some run>=2'] += any(r >= 2 for r in runs.values())
        print(fn.split('/')[-1], md.get('col'), md['idx'], 'k', k, 'cycle', cyc, 'edge meets', e, 'violators (elt, run, h)', bad)
print(dict(C))
