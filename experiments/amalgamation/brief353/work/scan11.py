# SAMPLES ONLY: lead pieces. X = exit-up on-time rows (lam notin R_k, q <= lam).
# NCC: no nonempty S subset X with succ (e in S, e<=lam_c, lam_e != lam_c) and pred (p in S, c<=lam_p, lam_p != lam_c).
# NCCm (mutant): distinct ROWS instead of distinct landings.
# SSC: every sideways c in X has a successor e in X (e<=lam_c, lam_e != lam_c).
import sys, json, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter(); ex=collections.defaultdict(list)
def gfp(X, ok):
    S=set(X)
    while True:
        T=set(c for c in S if ok(c,S))
        if T==S: return S
        S=T
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    Q=[q for q in R[k] if h[q]==k and q!=top]
    X=[q for q in Q if lam(q) not in R[k] and le[q][lam(q)]]
    lm={q:lam(q) for q in X}
    okL=lambda c,S: any(le[e][lm[c]] and lm[e]!=lm[c] for e in S) and any(le[c][lm[p]] and lm[p]!=lm[c] for p in S)
    okR=lambda c,S: any(le[e][lm[c]] and e!=c for e in S) and any(le[c][lm[p]] and p!=c for p in S)
    S1=gfp(X,okL); S2=gfp(X,okR)
    st[('NCC violated (closed cycle exists)',bool(S1))]+=1
    st[('NCCm violated',bool(S2))]+=1
    if S1: ex['ncc'].append(idx)
    side=[q for q in X if not le[q][F[q][lm[q]]]]
    for q in side:
        st[('SSC at sideways c', any(le[e][lm[q]] and lm[e]!=lm[q] for e in X))]+=1
print('models',len(POOL))
for kk,v in sorted(st.items(),key=str): print(v,kk)
print({k:v[:10] for k,v in ex.items()})
