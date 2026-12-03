"""samples only: candidate orders along witness edges c => t (both self-colours landing in Z)."""
import sys, json, glob, hashlib, collections, mdl
files = []
for pat in sys.argv[1:]: files += glob.glob(pat, recursive=True)
seen = set(); cnt = collections.Counter()
for fn in sorted(set(files)):
    try: data = json.load(open(fn))
    except Exception: continue
    if isinstance(data, dict): data = [data]
    if not isinstance(data, list): continue
    for d in data:
        if not isinstance(d, dict) or 'F' not in d or 'sets' not in d: continue
        try:
            F = d['F'] if isinstance(d['F'], list) else json.loads(d['F'])
            key = hashlib.md5(json.dumps([d['sets'], F]).encode()).hexdigest()
            if key in seen: continue
            seen.add(key); M = mdl.Mdl(d['sets'], F)
        except Exception: continue
        n, le, h, bot, phi = M.n, M.le, M.h, M.bot, M.phi
        if h[M.top] < 3 or any(y != bot and le[y][phi[y]] for y in range(n)) or any(h[y] > 2 for y in M.Z): continue
        try: nodes = [c for c in M.cols if M.lam(c) is not None and le[c][M.lam(c)] and M.lam(c) in M.Z]
        except Exception: continue
        for c in nodes:
            m = M.lam(c); S_ = M.S(m)
            for t in nodes:
                if not (le[t][m] and t in M.hcs and M.lam(t) != m and not any(le[q][M.lam(t)] for q in S_)): continue
                m2 = M.lam(t); ic, it = M.li(c), M.li(t)
                cnt['edges'] += 1
                cnt['i(t)<i(c)'] += it < ic; cnt['i(t)=i(c)'] += it == ic; cnt['i(t)>i(c)'] += it > ic
                lm = M.lam(m); lm2 = M.lam(m2)
                cnt['lam(m) lands'] += lm is not None
                if lm is not None:
                    cnt['t<=lam(m)'] += le[t][lm]; cnt['c<=lam(m)'] += le[c][lm]; cnt['lam(m)<=m'] += le[lm][m]
                    cnt['lam(m)=m2'] += lm == m2; cnt['m2<=lam(m)'] += le[m2][lm]
                if lm2 is not None:
                    cnt['lam(m2)<=m2'] += le[lm2][m2]; cnt['c<=lam(m2)'] += le[c][lm2]; cnt['lam(m2)=m'] += lm2 == m
                    cnt['lam(m2) lands'] += 1
                # X with phi(X) = t, X >= m / >= m2
                Xs = [X for X in M.hi if phi[X] == t]
                cnt['someX>=m'] += any(le[m][X] for X in Xs); cnt['someX>=m2'] += any(le[m2][X] for X in Xs)
                cnt['t self-closed (kappa)'] += 0
                cnt[('|S(m)|', len(S_))] += 1; cnt[('|S(m2)|', len(M.S(m2)))] += 1
                cnt['m2 star'] += M.star(m2)
print(cnt)
