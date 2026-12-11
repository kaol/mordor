# SAMPLES ONLY (never evidence): anatomy of late elements / exiting landings over stored W(k)+DiagFree models.
import sys, json, collections, functools
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter(); bad=collections.defaultdict(list)
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    Q=[q for q in R[k] if h[q]==k]; G=[q for q in Q if good(q)]
    T=[t for t in R[k] if h[t]==k+1]
    Rk=[x for x in R[k]]
    lamd={x:lam(x) for x in Rk}
    def rec(name,val):
        st[(name,val)]+=1
        if not val: bad[name].append(idx)
    rec('LateLandGood_all', all(any(lamd[g]==lamd[t] for g in G) for t in T))
    rec('LateLandGood_some', any(any(lamd[g]==lamd[t] for g in G) for t in T))
    rec('LateExit_all', all(lamd[t] not in R[k] for t in T))
    rec('LateExit_some', any(lamd[t] not in R[k] for t in T))
    cellat=lambda l: [q for q in Q if le[q][l] and le[q][F[q][l]]]
    rec('LateLandCell_all', all(cellat(lamd[t]) for t in T if h[lamd[t]]==k+1))
    ex=[x for x in Rk if lamd[x] not in R[k]]
    rec('ExitCellK_allRows', all(cellat(lamd[x]) for x in ex))
    rec('ExitCellK_onTime', all(cellat(lamd[x]) for x in ex if x in Q))
    # is every exit-cell q good?
    ec=[(x,q) for x in ex for q in cellat(lamd[x])]
    rec('ExitCell_q_good_all', all(good(q) for x,q in ec))
    rec('ExitCell_q_lands_there_all', all(lamd[q]==lamd[x] for x,q in ec))
    rec('GoodBelowLate', any(le[g][t] for g in G for t in T))
    # late entry
    for t in T:
        typ = 'R_{k-1}' if t in R[k-1] else ('a' if any(A[x]==t for x in R[k-1]) else ('b' if B[t] in R[k-1] else '?'))
        st[('late entry',typ)]+=1
    # exit cells: q <= F(q,l) for some on-time q at landing l of a LATE row with q <= t -> forced good
    rec('LateCell_exists', any(le[q][t] and le[q][F[q][lamd[t]]] and h[lamd[t]]==k+1 for t in T for q in Q))
    # super-descent reading: some on-time q, some y>=q (any element), height-(k+1) point p on desc(y), q<=F(q,p), y != q
    def P(y):
        d=desc(y); pts=[z for z in d if h[z]==k+1]; return pts[0] if pts else None
    sc=[(q,y) for q in Q for y in range(n) if le[q][y] and y!=q and P(y) is not None and le[q][F[q][P(y)]]]
    rec('SuperCell_other_row_exists', bool(sc))
    rec('SuperCell_top_row', any(P(top) is not None and le[q][F[q][P(top)]] for q in Q))
    st[('P(top) defined', P(top) is not None)]+=1
    st[('#good',min(len(G),3))]+=1
print("models",len(POOL))
for kk,v in sorted(st.items(),key=str): print(v,kk)
print({k:v[:6] for k,v in bad.items()})
