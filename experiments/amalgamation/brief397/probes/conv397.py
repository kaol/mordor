"""brief397 conv397.py: convert an abs397.py dump (order `le`, F on X) into the corpus model format of the testers
(keys sets, F, k, S): elements reordered by a linear extension (height, index) so that bottom is 0 and top is n-1, each
element represented by the bit set of its down-set (meets = intersections), F extended to all first arguments by
F(x,y) = join{F(x',y) : x' in X, x' <= x}.  Then `tight_probe.lattices(['file', out])` and FIX=out replay it in the
workers' own testers (ej411, cc413).
usage: conv397.py abs_dump.json out.json [label]"""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief397/probes')
from vrf_abs397 import to_corpus_model

d = json.load(open(sys.argv[1]))
m, join = to_corpus_model(d)
n = len(d['le']); le = d['le']
hgt = [0] * n
order0 = sorted(range(n), key=lambda x: bin(m['sets'][x]).count('1'))
for x in order0:
    hgt[x] = max([hgt[y] + 1 for y in range(n) if y != x and le[y][x]] or [0])
perm = sorted(range(n), key=lambda x: (hgt[x], x))     # new index i holds old element perm[i]
inv = {old: i for i, old in enumerate(perm)}
assert perm[0] == 0 and perm[-1] == 1
sets = [sum(1 << inv[y] for y in range(n) if le[y][x]) for x in perm]
F = [[inv[m['F'][perm[i]][perm[j]]] for j in range(n)] for i in range(n)]
S = sorted(inv[q] for q in m['S'])
out = dict(col=sys.argv[3] if len(sys.argv) > 3 else 'abs397', variant='abstract', spec='', idx=0, sets=sets, F=F, k=2,
           S=S, source=f"brief397 abs397.py dump {sys.argv[1].split('/')[-1]} (N={n}), converted by conv397.py",
           roles={nm: inv[o] for nm, o in dict(bot=0, top=1, t1=2, t2=3, t3=4, j31=5, a=6, j12=7, b=8, j23=9, c=10).items()})
json.dump(out, open(sys.argv[2], 'w'))
print('wrote', sys.argv[2], 'roles', out['roles'], 'S', S)
