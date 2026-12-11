"""Brief run 42: BANK REPLAY (no search) of the repaired lead ChordlessMeetCycle (MCc) and of MC, on stored models.
For each model (sets, F, k): Xr = height-k rows q != top with q < first landing; edges c -> e iff e <= lam_c,
lam_e != lam_c; every simple directed cycle (length >= 3) is listed with: chordless?, meet, height of meet, HT at
meet. A hit for MC = a simple cycle with HT at its meet; a hit for MCc = a CHORDLESS one.
Also: LH = HT at every element of height <= k-1 below some row of the cycle (the world's local consequence);
an LH-hit = a simple cycle with LH. Prints per model: #cycles, MC hits, MCc hits, LH hits.
usage: python3 mcc_bank.py FILE...  (bank json dict, or list of model dicts)"""
import sys, json, itertools
def lat(sets):
    n = len(sets); le = [[(sets[a] & ~sets[b]) == 0 for b in range(n)] for a in range(n)]
    pc = lambda a: bin(sets[a]).count('1'); order = sorted(range(n), key=pc)
    h = [0] * n
    for a in order: h[a] = max([h[t] + 1 for t in range(n) if le[t][a] and t != a] or [0])
    return n, le, h, order[-1]
def analyse(m):
    sets = m['sets']; F = m['F']; F = json.loads(F) if isinstance(F, str) else F; k = m['k']
    n, le, h, top = lat(sets)
    def glb(T):
        lbs = [t for t in range(n) if all(le[t][a] for a in T)]
        return next(t for t in lbs if all(le[u][t] for u in lbs))
    def lam(q):
        d = top
        for _ in range(n + 1):
            if h[d] <= k + 1: return d
            d = F[q][d]
    HT = [not any(h[y] >= k + 2 and le[F[t][y]][t] for y in range(n)) for t in range(n)]
    Xr = [q for q in range(n) if h[q] == k and q != top and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    lm = {q: lam(q) for q in Xr}
    E = {c: [e for e in Xr if e != c and le[e][lm[c]] and lm[e] != lm[c]] for c in Xr}
    cyc = []
    def dfs(st, path):
        for e in E[path[-1]]:
            if e == st and len(path) >= 3: cyc.append(list(path))
            elif e > st and e not in path: dfs(st, path + [e])
    for st in Xr: dfs(st, [st])
    out = {'n': n, 'H': h[top], 'k': k, 'ncyc': len(cyc), 'MC': [], 'MCc': [], 'LH': []}
    for C in cyc:
        r = len(C); s = glb(C)
        chordless = all(C[j] not in E[C[i]] for i in range(r) for j in range(r) if j != (i + 1) % r)
        lh = all(HT[t] for t in range(n) if h[t] <= k - 1 and any(le[t][q] for q in C))
        if HT[s]: out['MC'].append(C)
        if HT[s] and chordless: out['MCc'].append(C)
        if lh: out['LH'].append(C)
    return out
for f in sys.argv[1:]:
    d = json.load(open(f)); ms = d if isinstance(d, list) else [d]
    for i, m in enumerate(ms):
        if 'sets' not in m or 'F' not in m or 'k' not in m: continue
        o = analyse(m)
        print(f.split('/')[-1], i, m.get('col', '-'), {kk: (len(vv) if isinstance(vv, list) else vv) for kk, vv in o.items()},
              'MCc-HIT ' + str(o['MCc']) if o['MCc'] else '', 'LH-HIT ' + str(o['LH']) if o['LH'] else '', flush=True)
