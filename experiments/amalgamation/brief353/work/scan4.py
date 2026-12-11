# SAMPLES ONLY: combined walk on R_k: step(x) = lam_x if lam_x in R_k else b(lam_x); stop at on-time good.
import sys, json, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter(); ex=collections.defaultdict(list)
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    Q=set(q for q in R[k] if h[q]==k)
    def step(x):
        l=lam(x)
        return l if l in R[k] else B[l]
    ends=collections.Counter()
    for x0 in R[k]:
        if x0==top: continue
        seen=[x0]; x=x0
        while True:
            if x in Q and good(x): ends['good on-time']+=1; break
            if x not in R[k]: ends['escape']+=1; break
            y=step(x)
            if y in seen: ends['cycle len %d'%(len(seen)-seen.index(y))]+=1; break
            seen.append(y); x=y
    for kk,v in ends.items(): st[('walk end',kk)]+=v
    st[('model all walks end good', set(ends)=={'good on-time'})]+=1
    if set(ends)!={'good on-time'}: ex['notall'].append(idx)
    # escapes: b(lam_x) outside R_k when lam_x exits
    for x in R[k]:
        l=lam(x)
        if l not in R[k]: st[('exit: b(l) in R_k', B[l] in R[k], 'b(l)<=l', le[B[l]][l])]+=1
print('models',len(POOL))
for kk,v in sorted(st.items(),key=str): print(v,kk)
print({k:v[:10] for k,v in ex.items()})
