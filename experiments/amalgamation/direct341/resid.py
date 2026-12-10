import sys, json, collections
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
Ms = json.load(open(sys.argv[1])); shown = 0; st = collections.Counter()
for M in Ms:
    L = ss.Lat(M['sets']); F = M['F']; F = json.loads(F) if isinstance(F, str) else F
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = [y for y in range(n) if phi[y] == bot]
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lam(x):
        return next((z for z in desc(x) if h[z] <= 2), None)
    if any(lam(x) is None for x in Z) or not all(not le[lam(m)][m] for m in Z if h[m] == 2): continue
    def E(x, y):
        z = top
        while le[y][z]:
            z2 = F[x][z]
            if z2 == z: break
            z = z2
        return z
    hi = [y for y in range(n) if h[y] > 2]
    rel = {c: ([m for m in Z if h[m] == 2 and le[c][m]] or [c]) for c in Z if h[c] == 1}
    closed = lambda w: all(le[lam(r)][w] for c, rs in rel.items() if le[c][w] for r in rs)
    cuts = [w for w in hi if w != top and le[phi[top]][w] and closed(w)]
    for c, ms in rel.items():
        if ms == [c] or len(ms) < 2: continue
        lm = top
        for m in ms: lm = L.meet[lm][lam(m)]
        if not le[lm][c]: continue
        for w in cuts:
            if not le[c][w]: continue
            for y in hi:
                if not le[y][w] or phi[y] != c: continue
                Es = [E(m, y) for m in ms]
                e = top
                for x in Es: e = L.meet[e][x]
                # which descents: index of E in desc, and is E's predecessor >= y
                st[('n_lines', len(ms), 'meetE^w h', h[L.meet[e][w]], 'Es heights', tuple(sorted(h[x] for x in Es)))] += 1
                if shown < 4:
                    shown += 1
                    print('c', c, 'w', w, 'h(w)', h[w], 'y', y, 'lines', ms, 'lams', [lam(m) for m in ms], 'Es', Es, 'meetE^w', L.meet[e][w], 'Fcy', F[c][y], 'descs', [desc(m) for m in ms])
for k, v in sorted(st.items(), key=str)[:20]: print(v, k)
