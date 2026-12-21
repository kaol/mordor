"""§34.3z³⁸⁰ anat380w.py: anatomy of the AtomPin counterexample (samples only; one fixed model)."""
import json, sys
sys.path.insert(0,'/home/user/mordor/experiments/separation'); import separator_stages as ss
m=json.load(open(sys.argv[1])); m = m[0] if isinstance(m, list) else m
L=ss.Lat(m['sets']); F=m['F']; k=2; n=L.n; le=L.le; h=L.rank; top=L.top; jn=L.join
def lam(q):
    u=top
    for _ in range(n+2):
        if h[u]<=k+1: return u
        u=F[q][u]
X=[q for q in range(n) if h[q]==k and lam(q) is not None and le[q][lam(q)] and q!=lam(q)]
E={c:[e for e in X if e!=c and le[e][lam(c)] and lam(e)!=lam(c)] for c in X}
def core(V):
    V=set(V)
    while True:
        T={c for c in V if any(e in V for e in E[c])}
        if T==V: return T
        V=T
print('cycle above an atom:', [a for a in range(n) if h[a]==1 and core([q for q in X if le[a][q]])])
fails=[(a,y) for a in range(n) if h[a]==1 for y in range(n) if h[y]>=4 and le[a][y] and le[F[a][y]][a]]
print('HT fails (atom, column, h):', [(a,y,h[y]) for a,y in fails])
print('flat (F(⊥,r)=⊥) r>⊥:', [r for r in range(1,n) if F[0][r]==0], 'full:', [r for r in range(n) if F[r][top]==top][:12])
cy=[int(x) for x in sys.argv[2].split(',')]
for i in range(len(cy)):
    c,e=cy[i],cy[(i+1)%len(cy)]; J=jn[lam(c)][lam(e)]
    print(c,'->',e,'lam',lam(c),lam(e),'J',J,'h',h[J],'F(⊥,J)',F[0][J],'h',h[F[0][J]],'pref',le[F[0][J]][J],
          'fails with col in [lam_c,J]', [(a,y) for a,y in fails if le[lam(c)][y] and le[y][J]], 'col >= J', [(a,y) for a,y in fails if le[J][y]])
