import json, sys
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation')
import tight_probe as tp
ss = tp.ss
for M in json.load(open(sys.argv[1])):
    L = ss.Lat(M['sets']); F = M['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Zs = [y for y in range(n) if phi[y] == bot]
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lamf(x):
        d = desc(x); i = next((i for i, z in enumerate(d) if h[z] <= 2), None); return (d[i], i) if i is not None else (None, None)
    cols = M['colours']; atoms = [a for a in range(n) if h[a] == 1]
    PJ = [z for z in Zs if h[z] == 2 and sum(le[c][z] for c in cols) >= 2]
    Cp = lambda m: [phi[X] for X in range(n) if h[X] > 2 and h[phi[X]] == 1 and le[phi[X]][m]]
    print('model colours', cols, 'colour landings', {c: lamf(c) for c in cols}, 'exit?', {c: lamf(c)[0] not in Zs for c in cols})
    for m in PJ:
        l, i = lamf(m)
        print(f'   pj {m}: atoms {[a for a in atoms if le[a][m]]} cols {[c for c in cols if le[c][m]]} Cprime {sorted(set(Cp(m)))} lam {l} idx {i} self {l == m} | colour rows with landing >= some colour of m: {[c for c in cols if any(le[d][lamf(c)[0]] for d in cols if le[d][m])]}')
