# samples only: for each 2-cycle, rows x >= B whose descent passes a height-2 p with phi(p) = phi(lambda(B))
import json, sys, itertools
sys.path.insert(0, '..'); import ks_probe as kp; ss = kp.ss
for path in sys.argv[1:]:
    ms = json.load(open(path)); ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
        L = ss.Lat(m['sets']); F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top; phi = F[bot]; Z = {y for y in range(n) if phi[y] == bot}
        def desc(x):
            z = top; s = []
            while z not in s: s.append(z); z = F[x][z]
            return s
        def li(x): return next(j for j, z in enumerate(desc(x)) if h[z] <= 2)
        lam = lambda x: desc(x)[li(x)]
        at = [a for a in range(n) if h[a] == 1 and a in Z]
        for c, d in itertools.combinations(at, 2):
            if lam(c) != d or lam(d) != c: continue
            U = desc(c)[li(c) - 1]; V = desc(d)[li(d) - 1]; B = L.meet[U][V]; p = lam(B); q = phi[p]
            rows = [x for x in range(n) if le[B][x] and p in desc(x)]
            print(path.split('/')[-1][:30], f'c{c} d{d} U{U} V{V} B{B}(h{h[B]}) lamB {p} phi {q}', 'rows x>=B through lamB:', [(x, h[x]) for x in rows][:12],
                  'U,V,J through:', p in desc(U), p in desc(V), p in desc(L.join[c][d]), ' p<=U,V:', le[p][U], le[p][V], ' desc U', [(z, h[z]) for z in desc(U)][:8])
