# Bank replay (no search): NCC (no closed cycle in the exit-up digraph) and SinkCert (some sink good), with mutants,
# on every banked model (experiments/amalgamation/bank/*.json) that lies in W(k) ∧ DiagFree(k).
import sys, json, glob, os
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
def ev(M):
    c=ctx(M)
    if not (c['world'] and c['df']): return None
    L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];A=c['A'];top=c['top'];desc=c['desc'];lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    Q=[q for q in R[k] if h[q]==k and q!=top]
    X=[q for q in Q if lam(q) is not None and lam(q) not in R[k] and le[q][lam(q)] and lam(q)!=q]; lm={q:lam(q) for q in X}
    def edge(a,e,mut): return a!=e and le[e][lm[a]] and (mut or lm[e]!=lm[a])
    def closed(mut):
        S=set(X)
        while True:
            T=set(x for x in S if any(edge(x,e,mut) for e in S) and any(edge(p,x,mut) for p in S))
            if T==S: return S
            S=T
    sinks=[x for x in X if not any(edge(x,e,False) for e in X)]
    return dict(n=L.n,H=L.height,k=k,X=len(X),NCC=not closed(False),NCCm=not closed(True),SinkCert=any(good(x) for x in sinks),SinkAll=all(good(x) for x in sinks))
files=sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json'))
tot=0
for f in files:
    try: d=json.load(open(f))
    except Exception as e: continue
    Ms=d if isinstance(d,list) else [d]
    for M in Ms:
        if not isinstance(M,dict) or 'sets' not in M or 'F' not in M or 'k' not in M: continue
        try: r=ev(M)
        except Exception as e: print(os.path.basename(f),'ERR',e); continue
        if r is None: continue
        tot+=1; print(os.path.basename(f), r)
print('bank models in world:',tot)
