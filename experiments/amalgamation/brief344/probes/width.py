"""Corpus coordinates (no SAT): |L|, H, width = largest antichain (exact, bitmask branch and bound)."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from tight_probe import lattices
def width(L):
    n = L.n; comp = [sum(1 << j for j in range(n) if L.le[i][j] or L.le[j][i]) for i in range(n)]
    best = 0
    def go(cand, size):
        nonlocal best
        if size + bin(cand).count('1') <= best: return
        if not cand: best = max(best, size); return
        i = (cand & -cand).bit_length() - 1
        go(cand & ~comp[i], size + 1); go(cand & ~(1 << i), size)
    go((1 << n) - 1, 0); return best
for spec in sys.argv[1:]:
    a = spec.split(); out = []
    for L in lattices(a):
        if L.height >= int(a[-1]) if False else True: out.append((L.n, L.height, width(L)))
    print(spec, out)
