"""Room coordinates of the corpora (definitions): |L| range, height, width (largest antichain) range, and the largest
number of atoms below one height-2 element (an upper bound for k, the colours under one pair-join)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from planted_lat import lattices
import make_cex as C
for args in (['planted','6','5','3','30','3'], ['planted','8','5','5','15','3'], ['planted','8','4','7','10','4'], ['planted','8','7','11','8','3'], ['planted','8','4','9','8','5']):
    Ls = [L for L in lattices(args) if L.rank[L.top] >= 3]
    if args[3] == '11': Ls = [L for L in Ls if L.n <= 40]
    ws = [C.width(L) for L in Ls]; ks = [max((sum(1 for a in range(L.n) if L.rank[a] == 1 and L.le[a][m]) for m in range(L.n) if L.rank[m] == 2), default=0) for L in Ls]
    print(' '.join(args), f'lattices {len(Ls)} |L| {min(L.n for L in Ls)}-{max(L.n for L in Ls)} H {sorted({L.rank[L.top] for L in Ls})} width {min(ws)}-{max(ws)} atoms-under-one-h2 max {max(ks)}')
