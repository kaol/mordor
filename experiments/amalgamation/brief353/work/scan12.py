# SAMPLES ONLY: sinks of the exit-up digraph (c -> e iff e in X, e <= lam_c, lam_e != lam_c). SinkGood: every sink is good.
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
    lm={q:lam(q) for q in X}
    sinks=[c_ for c_ in X if not any(le[e][lm[c_]] and lm[e]!=lm[c_] for e in X)]
    srcs=[c_ for c_ in X if not any(le[c_][lm[p]] and lm[p]!=lm[c_] for p in X)]
    st[('#X>0',len(X)>0,'#sinks>0',len(sinks)>0)]+=1
    for s_ in sinks: st[('sink good',good(s_))]+=1
    for s_ in srcs: st[('source good',good(s_))]+=1
    st[('model: every sink good',all(good(s_) for s_ in sinks))]+=1
    st[('model: some sink good',any(good(s_) for s_ in sinks))]+=1
    # line-level sink: landing l in Lam such that every exit-up row below l lands at l
    Lam=set(lm.values())
    lsinks=[l for l in Lam if all(lm[e]==l for e in X if le[e][l])]
    st[('model: every sink-landing is a good row landing', all(any(good(q) and lm[q]==l for q in X) for l in lsinks))]+=1
    if not all(good(s_) for s_ in sinks): ex['sinkbad'].append(idx)
print('models',len(POOL))
for kk,v in sorted(st.items(),key=str): print(v,kk)
print({k:v[:10] for k,v in ex.items()})
