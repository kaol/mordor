# Width (largest antichain, Dilworth via bipartite matching) of each corpus lattice; no SAT, no F.
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/separation'); sys.path.insert(0, '/home/user/mordor/experiments/amalgamation')
sys.path.insert(0, sys.path[0] if False else __import__('os').path.dirname(__file__))
from planted_lat import lattices
from separator_stages import Lat
def width(L):
    n = L.n; adj = [[j for j in range(n) if j != i and L.le[i][j]] for i in range(n)]; mt = [-1] * n
    def aug(u, seen):
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                if mt[v] < 0 or aug(mt[v], seen): mt[v] = u; return True
        return False
    return n - sum(aug(u, set()) for u in range(n))
a = sys.argv[1:]
if __name__ != '__main__': a = None
elif a[0] == 'file':
    for p in a[1:]:
        r = json.load(open(p)); r = r[0] if isinstance(r, list) else r; L = Lat(r['sets'])
        print(p.split('/')[-1], f'n={L.n} H={L.height} width={width(L)}')
elif a:
    for i, L in enumerate(lattices(a)):
        if L.rank[L.top] < 3: continue
        print(f'#{i} n={L.n} H={L.height} width={width(L)}')
