"""FREE analysis (brief run 31, programme 2): every stored model (sets, F) with a(bot)=bot, ZT, h(top)>=3 and landing
colour rows.  For each pair of colour rows whose landings share NO colour (hint fails), compute
  T  = least prefixed point of phi above L1 v L2,   g = phi(T),
and record: is g in Z, height of g, colours below g, whether g is a pair-join, the landing of row g (if it lands)
and whether lambda(g) <= g (self-landing).  Also checks Tb at colour rows / NoFix to tag the world (W-like or not).
Samples only (stored models); quantifier: per stored model, per hint-failing pair."""
import json, glob, itertools, sys
from collections import Counter
A='/home/user/mordor/experiments/amalgamation'
seen=set(); C=Counter(); ex=[]
for f in sorted(glob.glob(A+'/**/*.json', recursive=True)):
    try: D=json.load(open(f))
    except Exception: continue
    items = D if isinstance(D,list) else [D]
    if isinstance(D,dict) and 'models' in D and isinstance(D['models'],list): items=D['models']
    for d in items:
        if not isinstance(d,dict) or 'sets' not in d or 'F' not in d: continue
        sets=d['sets']; F=d['F']; n=len(sets)
        key=json.dumps([sets,F])
        if key in seen: continue
        seen.add(key)
        try:
            le=[[(sets[i]&~sets[j])==0 for j in range(n)] for i in range(n)]
            order=sorted(range(n),key=lambda i:bin(sets[i]).count('1')); h=[0]*n
            for j in order: h[j]=max([h[i]+1 for i in range(n) if i!=j and le[i][j]] or [0])
            bot=order[0]; top=order[-1]; phi=F[bot]
            if h[top]<3: continue
            g0=top
            while phi[g0]!=g0: g0=phi[g0]
            if g0!=bot: continue
            Z=[y for y in range(n) if phi[y]==bot]
            if any(h[y]>2 for y in Z): continue
            def desc(x):
                z=top; s=[]
                while z not in s: s.append(z); z=F[x][z]
                return s
            def lam(x): return next((z for z in desc(x) if h[z]<=2), None)
            cols=sorted({phi[w] for w in range(n) if h[phi[w]]==1 and phi[w] in Z})
            if any(lam(c) is None for c in cols): continue
            C['models']+=1
            tb=all(not le[F[c][y]][c] for c in cols for y in range(n) if h[y]>2)
            nofix=not any(h[q]==1 and lam(q) is not None and lam(q) not in Z and phi[lam(q)]==q for q in Z)
            pjs=[m for m in Z if h[m]==2 and sum(le[c][m] for c in cols)>=2]
            Wlike = tb and nofix and len(pjs)>0 and all(lam(m) is not None for m in pjs)
            if Wlike: C['Wlike']+=1
            K={c:frozenset(e for e in cols if le[e][lam(c)]) for c in cols}
            bad=[(a,b) for a,b in itertools.combinations(cols,2) if not (K[a]&K[b])]
            if not bad: continue
            C['hintfail_models']+=1; C['hintfail_W' if Wlike else 'hintfail_other']+=1
            def join(a,b):
                u=sets[a]|sets[b]; return min((t for t in range(n) if u&~sets[t]==0), key=lambda t:bin(sets[t]).count('1'))
            for a,b in bad:
                L1,L2=lam(a),lam(b); J=join(L1,L2)
                pre=[T for T in range(n) if le[J][T] and le[phi[T]][T]]
                T=min(pre,key=lambda t:bin(sets[t]).count('1'))
                assert all(le[T][t] for t in pre)
                g=phi[T]; gc=[c for c in cols if le[c][g]]
                gZ = g in Z; lg = lam(g)
                tag=('W ' if Wlike else 'o ')+f'g_inZ={gZ} h(g)={h[g]} #cols(g)={len(gc)} pj={g in pjs} lam(g)<=g={lg is not None and le[lg][g]} lands={lg is not None}'
                C[tag]+=1
                if len(ex)<8 and Wlike: ex.append((f,a,b,L1,L2,T,g,gc,lg))
        except Exception as e:
            C['err']+=1
for k,v in sorted(C.items()): print(f'{v:6d}  {k}')
for e in ex: print('  ex', e)
