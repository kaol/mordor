# SAMPLES ONLY: a row x in R_k as a common super-descent for all rows below it.
# XCell(x): some on-time q <= x has q <= F(q, l) for some l on x's descent with h l = k+1 (then q good by good_of_superDesc).
import sys, json, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter(); ex=collections.defaultdict(list)
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    Q=[q for q in R[k] if h[q]==k and q!=top]
    X=[q for q in Q if lam(q) not in R[k] and le[q][lam(q)]]
    def xcell(x, onlyX):
        cand=[q for q in (X if onlyX else Q) if le[q][x]]
        if not cand: return None
        pts=[d for d in desc(x) if h[d]==k+1]
        return any(le[q][F[q][d]] for q in cand for d in pts)
    late=[y for y in R[k] if h[y]==k+1]
    for y in late:
        v=xcell(y,False); st[('late y: some on-time q<=y has cell on y-descent',v)]+=1
        v2=xcell(y,True); st[('late y: some exit-up q<=y has cell on y-descent',v2)]+=1
    st[('model: SOME late y with XCell(all q)', any(xcell(y,False) for y in late))]+=1
    st[('model: EVERY late y above an on-time q has XCell', all(xcell(y,False) for y in late if xcell(y,False) is not None))]+=1
    allx=[x for x in R[k] if x!=top]
    st[('model: EVERY row x in R_k above an on-time q has XCell', all(xcell(x,False) for x in allx if xcell(x,False) is not None))]+=1
    if not any(xcell(y,False) for y in late): ex['nolateX'].append(idx)
print('models',len(POOL))
for kk,v in sorted(st.items(),key=str): print(v,kk)
print({k:v[:10] for k,v in ex.items()})
