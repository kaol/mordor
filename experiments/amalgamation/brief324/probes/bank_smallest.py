r"""Brief run 30: copy the smallest stored model of a mutant/profile column into cex/ as {sets, F, statement, coords},
after re-checking it from the definitions (independent of rotpoly_probe.replay: descents, closedness, ZT recomputed).
Usage: python3 bank_smallest.py DUMP.json NAME 'statement it refutes' KIND   (KIND: cpoly_noZT | rotm)"""
import sys, json, itertools
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
dump, name, stmt, kind = sys.argv[1:5]
ms = json.load(open(dump)); m = min(ms, key=lambda d: len(d['sets']))
L = ss.Lat(m['sets']); F = m['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top; phi = F[bot]
assert all(le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n) for y2 in range(n) if le[y][y2])
def lam(x):
    y, seen = top, {top}
    while h[y] > 2:
        y = F[x][y]
        if y in seen: return None
        seen.add(y)
    return y
closed = lambda Lm: all(le[A][Lm] or not le[A][L.join[phi[A]][Lm]] for A in range(n))
atoms = [a for a in range(n) if h[a] == 1]
lines = {(a, b): L.join[a][b] for a in atoms for b in atoms if a != b and h[L.join[a][b]] == 2}
found = None
for k in (4, 5, 6):
    for P in itertools.permutations(atoms, k):
        ms_ = [lines.get((P[i], P[(i + 1) % k])) for i in range(k)]
        if None in ms_ or any(ms_[i] == ms_[(i + 1) % k] for i in range(k)): continue
        if kind == 'cpoly_noZT' and all(closed(x) for x in ms_): found = P; break
        if kind == 'rotm' and all(lam(P[i]) == ms_[i] and phi[ms_[i]] == bot for i in range(k - 1)): found = P; break
    if found: break
assert found, 'model does not re-check'
zt = all(phi[y] != bot for y in range(n) if h[y] > 2)
width = max(sum(1 for j in range(n) if h[j] == r) for r in range(L.height + 1))
out = dict(sets=m['sets'], F=F, statement=stmt, coords=dict(n=n, H=L.height, width=width, polygon=list(found),
           k=len(found), ZT=zt, lambdas={str(c): lam(c) for c in found}), source=dump, minimized='smallest stored model, not minimized further')
json.dump(out, open(f'../cex/{name}.json', 'w'))
print(name, out['coords'])
