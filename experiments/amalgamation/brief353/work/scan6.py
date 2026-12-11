# SAMPLES ONLY: column view. P = {p : h p = k+1, p notin R_k, b(p) in R_k}; P_on = those with b(p) on-time.
import sys, json, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter(); ex=collections.defaultdict(list)
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    rise=lambda g: le[g][A[g]] and A[g]!=g
    def DL(q,p):
        for y in range(n):
            if le[y][F[q][L.join[p][y]]] and not le[y][p]: return False
        return True
    Q=[q for q in R[k] if h[q]==k and q!=top]
    P=[p for p in range(n) if h[p]==k+1 and p not in R[k] and B[p] in R[k]]
    Pon=[p for p in P if h[B[p]]==k]
    st[('P nonempty',bool(P),'P_on nonempty',bool(Pon))]+=1
    for p in Pon:
        cq=B[p]
        st[('P_on col','feeder good',good(cq),'is its landing',lam(cq)==p,'DL',DL(cq,p))]+=1
    nr=sum(1 for q in Q if rise(q)); ng=sum(1 for q in Q if good(q) and not rise(q))
    st[('model risers>0',nr>0,'nonriser good>0',ng>0)]+=1
    # columns fed by same on-time c
    cnt=collections.Counter(B[p] for p in Pon)
    st[('max #cols per on-time feeder',max(cnt.values()) if cnt else 0)]+=1
    # column DL at b-bar: greatest fixpoint of column p
    if not Pon: ex['noPon'].append(idx)
print('models',len(POOL))
for kk,v in sorted(st.items(),key=str): print(v,kk)
print({k:v[:10] for k,v in ex.items()})
