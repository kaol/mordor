import sys, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from tight_probe import lattices
for c in [['tall','8','4','1','8'],['tall','9','6','1','8'],['tall','10','4','1','8'],['closure','6','12','9','8'],['tall','10','6','1','8'],['tall','9','4','1','8'],['tall','8','6','1','8']]:
    out = []
    for i, L in enumerate(lattices(c)):
        n = L.n; le = L.le
        # width = max antichain via Dilworth/bipartite matching
        adj = {x: [y for y in range(n) if y != x and le[x][y]] for x in range(n)}
        match = {}
        def aug(x, seen):
            for y in adj[x]:
                if y in seen: continue
                seen.add(y)
                if y not in match or aug(match[y], seen): match[y] = x; return True
            return False
        m = sum(aug(x, set()) for x in range(n))
        lvl = max(sum(1 for x in range(n) if L.rank[x] == r) for r in range(L.height + 1))
        out.append((n, L.height, n - m, lvl))
    print(' '.join(c), out)
