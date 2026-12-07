"""brief run 31: store the smallest SAT model of a column as a counterexample JSON {sets, F, statement, coords},
after re-checking it with check31 (definitional)."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check31 import check31
import tight_probe as tp, bank
src, col, out, statement = sys.argv[1:5]
ms = json.load(open(src)); ms.sort(key=lambda m: len(m['sets']))
m = ms[0]; L = tp.ss.Lat(m['sets']); r = check31(L, m['F'], col); assert r['ok'], r
k = max((sum(1 for a in range(L.n) if L.rank[a] == 1 and L.le[a][z]) for z in range(L.n) if L.rank[z] == 2), default=0)
coords = dict(L=L.n, H=L.height, width=bank.width(L), k=k)
json.dump(dict(sets=m['sets'], F=m['F'], statement=statement, column=col, source=os.path.basename(src), coords=coords, witness=str(r['wit']), lam={str(a): b for a, b in r['lam'].items()} if r.get('lam') else None), open(out, 'w'))
print(out, coords, r['wit'])
