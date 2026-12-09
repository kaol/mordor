import sys, json, ks_probe as kp
D = frozenset(sys.argv[2].split(',')) if len(sys.argv) > 2 else frozenset(['noCG', 'noPJ', 'noUnb', 'noTb'])
for m in json.load(open(sys.argv[1])):
    L = kp.ss.Lat(m['sets']); F = m['F']; n = L.n; h = L.rank; le = L.le; bot = L.bot; phi = F[bot]
    Zs = {y for y in range(n) if phi[y] == bot}; hi = [y for y in range(n) if h[y] > 2]
    def desc(x):
        out = [L.top]
        while h[out[-1]] > 2 and len(out) < 50: out.append(F[x][out[-1]])
        return out
    def lam(x): d = desc(x); return d[-1] if h[d[-1]] <= 2 else None
    def tb(x): return all(not le[F[x][y]][x] for y in hi)
    atoms = [x for x in range(n) if h[x] == 1]
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    fx = {q for q in atoms if q in Zs and lam(q) is not None and lam(q) not in Zs and phi[lam(q)] == q}
    def cl(c):
        S = {c}; fr = [c]
        while fr:
            x = fr.pop()
            for e in cols:
                if e not in S and le[e][lam(x)]: S.add(e); fr.append(e)
        return S
    sinks = [cl(c) for c in cols if not (cl(c) & fx) and all(c in cl(e) for e in cl(c))]
    sinks = [set(s) for s in {frozenset(s) for s in sinks}]
    badTb = [x for x in Zs if x != bot and not tb(x)]
    print('n', n, 'fixed', sorted(fx), 'sinks', [sorted(s) for s in sinks])
    for S in sinks:
        print('  sink', {c: (lam(c), h[lam(c)], lam(c) in Zs, 'phi', phi[lam(c)]) for c in sorted(S)})
    print('  Tb fails at', [(x, h[x], 'lam', lam(x), 'selfl', lam(x) is not None and le[lam(x)][x]) for x in badTb])
