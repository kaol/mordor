# SAMPLES ONLY (stored residue models, read-only): the restriction F ⊓ w at every w != top with h w >= k+2.
#  IW(w)   : restricted world: w ∉ R^w_{k+1}, R^w_{k+1} tight
#  INC(w)  : R^w_j ⊆ R_j for j <= k+1
#  XF(w)   : every F_w-good g ∈ R^w_k (g != w, h g >= k) is F-good, in R_k, on time
#  LR(w)   : every such g has F_w-landing = F-landing (landing reflection; level-1 analogue refuted §335)
#  TOP(q)  : q on time, lam_q <= Phi_q(top) and Phi_q(lam_q) = q
import sys, json, glob, collections, hashlib, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf import C
import separator_stages as ss
A = '/home/user/mordor/experiments/amalgamation/'
files = [f for f in glob.glob(A + 'verdict344/rg2_*.json') + glob.glob(A + 'direct345/rg3_*.json') + glob.glob(A + 'direct347/*.json') + glob.glob(A + 'verdict346/*.json') + glob.glob(A + 'brief346/runs/*.json')]
seen = set(); T = collections.Counter(); keep = collections.defaultdict(list)
for f in files:
    try: Ms = json.load(open(f))
    except Exception: continue
    if not isinstance(Ms, list): Ms = [Ms]
    for M in Ms:
        if not isinstance(M, dict) or 'sets' not in M: continue
        key = hashlib.md5(json.dumps([M['sets'], M['F']]).encode()).hexdigest()
        if key in seen: continue
        seen.add(key); L = ss.Lat(M['sets'])
        for k in range(2, L.height - 1):
            c = C(M['sets'], M['F'], k, L)
            if not (c.world() and c.diagfree()): continue
            le, h = c.le, c.h; kk = 'k%d' % k
            anyIW = False; anyRW = False
            for w in range(c.n):
                if w == c.top or h[w] < k + 2: continue
                dom = [x for x in range(c.n) if le[x][w]]
                Gl = [[L.meet[c.F[x][y]][w] if (le[x][w] and le[y][w]) else 0 for y in range(c.n)] for x in range(c.n)]
                Rw = c.stages(Gl, dom, w, c.bot, k + 1)
                iw = w not in Rw[k + 1] and all(h[z] <= k + 1 for z in Rw[k + 1]) and any(h[z] >= k + 1 for z in Rw[k])
                inc = all(Rw[j] <= c.R[j] for j in range(k + 2))
                gs = [g for g in Rw[k] if g != w and h[g] >= k and (le[g][c.a(g, Gl, w)] or g in c.desc(g, Gl, w))]
                xf = all(g in c.R[k] and h[g] == k and c.good(g) for g in gs)
                def lamw(g):
                    d = c.desc(g, Gl, w); return next((z for z in d if h[z] <= k + 1), None)
                lr = all(lamw(g) == c.land(g)[1] for g in gs)
                gx = [g for g in gs if h[g] == k]
                if iw and inc: T[kk, 'IWINC cut', 'restricted good exists' if gx else 'NO restricted good'] += 1
                T[kk, 'cut', 'IW' if iw else '-', 'INC' if inc else '-', 'XF' if xf else 'XF FAILS', 'LR' if lr else 'LR fails'] += 1
                if iw and not xf: keep['XFfail_IW'].append(dict(sets=M['sets'], F=M['F'], k=k, w=w))
                if iw and inc and not xf: keep['XFfail_IWINC'].append(dict(sets=M['sets'], F=M['F'], k=k, w=w))
                anyIW |= iw; anyRW |= (iw and xf)
            if not anyRW and not c.DIP(): keep['noCutNoDip_'+kk].append(dict(sets=M['sets'], F=M['F'], k=k, n=c.n, H=L.height, src=f))
            T[kk, 'model', 'some IW' if anyIW else 'no IW', 'some IW&XF' if anyRW else 'no IW&XF', 'DIP' if c.DIP() else 'noDIP'] += 1
            top = any(c.land(q)[1] is not None and le[c.land(q)[1]][c.Phi(q, c.top)] and c.Phi(q, c.land(q)[1]) == q for q in c.ontime())
            T[kk, 'model', 'cover: DIP|IW&XF|TOP', (c.DIP() or anyRW or top)] += 1
for x in sorted(T, key=str): print(T[x], x)
for kk, v in keep.items(): json.dump(v[:50], open('samples3_%s.json' % kk, 'w')); print(kk, len(v))
