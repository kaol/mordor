"""brief417 anat417.py -- anatomy (samples only) of the FlatGfpJ witnesses in one model: for each flat y <= J with a high
post-fixed point, print y, h(y), F(bot,top)=u relation, which lines / rows / edge joins lie above or below y, a(y), and
the high post-fixed points z of row y with their relation to J and to the edge joins."""
import sys, json
sys.argv = [sys.argv[0]] + sys.argv[1:]
exec(open(__file__.replace('anat417.py', 'vrf417.py')).read().split("print('lattice ok")[0])
S = d.get("S") or []
ALL = __import__("os").environ.get("ALL") == "1"
J = lam[S[0]]
for c in S: J = JN[J][lam[c]]
u = F[bot][top]
ie = [(c, e, JN[lam[c]][lam[e]]) for c in S for e in S if edge(c, e)]
print('S', S, 'lines', {c: lam[c] for c in S}, 'J', J, 'h', h[J], 'u', u, 'h', h[u], 'u flat', F[bot][u] == bot, 'a(u)', A[u])
print('edge joins', ie)
for y in range(n):
    if F[bot][y] != bot or (not ALL and not le[y][J]): continue
    posts = [z for z in high if le[z][F[y][z]]]
    if not posts: continue
    maxp = [z for z in posts if not any(z != w and le[z][w] for w in posts)]
    print(f' y={y} h{h[y]} a(y)={A[y]}(h{h[A[y]]}) y=u:{y==u} y<=u:{le[y][u]} below lines of {[c for c in S if le[y][lam[c]]]} above rows {[c for c in S if le[c][y]]}'
          f' | max high post-fixed z: {[(z, h[z], "J<=z" if le[J][z] else ("z<=J" if le[z][J] else "inc")) for z in maxp]}'
          f' | edge joins <= a(y): {[(c,e) for c,e,j in ie if le[j][A[y]]]}')
