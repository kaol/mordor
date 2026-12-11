# SAMPLES ONLY: diagonal structure of on-time rows in stored W(k)+DiagFree models.
import sys, json, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter(); bad=collections.defaultdict(list)
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    rise=lambda g: le[g][A[g]] and A[g]!=g
    dg=lambda g: g in desc(g)
    good=lambda g: le[g][A[g]] or dg(g)
    pre=lambda x: le[F[x][x]][x]; post=lambda x: le[x][F[x][x]]
    Q=[q for q in R[k] if h[q]==k]; G=[q for q in Q if good(q)]
    def rec(name,val):
        st[(name,val)]+=1
        if not val: bad[name].append(idx)
    for g in G: st[('good kind', 'rise' if rise(g) else ('fixed a=g' if A[g]==g else 'descent'), 'pre' if pre(g) else '-', 'post' if post(g) else '-')]+=1
    PQ=[q for q in Q if pre(q)]
    rec('exists on-time pre-diag', bool(PQ))
    rec('every on-time pre-diag good', all(good(q) for q in PQ))
    rec('exists on-time riser', any(rise(q) for q in Q))
    rec('every on-time riser good', True)
    st[('#on-time pre-diag',min(len(PQ),4))]+=1
    st[('#on-time',min(len(Q),8))]+=1
    # pre-diagonal elements of height >= k+2, != top (exact lower restrictions)
    hp=[x for x in range(n) if x!=top and h[x]>=k+2 and pre(x)]
    rec('exists high pre-diag != top', bool(hp))
    # b of good landing etc
    for g in G:
        l=lam(g); st[('good: b(lam) kind', 'b(l)=g' if B[l]==g else ('b(l)<g' if le[B[l]][g] else 'other'))]+=1
print('models',len(POOL))
for kk,v in sorted(st.items(),key=str): print(v,kk)
print({k:v[:8] for k,v in bad.items()})
