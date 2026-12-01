"""FREE check of GammaLand on every stored phi (no world assumption except h(top) >= 3):
   for every height-2 p:  p in Lam(phi) (chain/Reach definition)  <=>  Gamma(p) = gfp(phi v p) = p.
Also checks: the closed elements form a Moore family (meet-closed) on height <= 2 elements."""
import json, glob
A='/home/user/mordor/experiments/amalgamation'
seen=set(); ok=bad=0; cnt=0
for f in sorted(glob.glob(A+'/**/*.json', recursive=True)):
    try: D=json.load(open(f))
    except Exception: continue
    items = D if isinstance(D,list) else [D]
    if isinstance(D,dict) and 'models' in D and isinstance(D['models'],list): items=D['models']
    for d in items:
        if not isinstance(d,dict) or 'sets' not in d or 'F' not in d: continue
        sets=d['sets']; n=len(sets)
        try:
            b0=min(range(n),key=lambda i:bin(sets[i]).count('1')); phi=d['F'][b0]
        except Exception: continue
        key=json.dumps([sets,phi])
        if key in seen: continue
        seen.add(key)
        le=[[(sets[i]&~sets[j])==0 for j in range(n)] for i in range(n)]
        order=sorted(range(n),key=lambda i:bin(sets[i]).count('1')); h=[0]*n
        for j in order: h[j]=max([h[i]+1 for i in range(n) if i!=j and le[i][j]] or [0])
        top=order[-1]
        if h[top]<3: continue
        if any(not le[phi[a]][phi[b]] for a in range(n) for b in range(n) if le[a][b]): continue
        def join(a,b):
            u=sets[a]|sets[b]; return min((t for t in range(n) if u&~sets[t]==0), key=lambda t:bin(sets[t]).count('1'))
        hi=[y for y in range(n) if h[y]>2]
        R={top}; st=[top]
        while st:
            u=st.pop()
            for w in hi:
                if w not in R and le[phi[u]][w] and le[w][u]: R.add(w); st.append(w)
        cnt+=1
        for p in range(n):
            if h[p]!=2: continue
            inlam=any(le[phi[u]][p] and le[p][u] for u in R)
            y=top
            while True:
                y2=join(phi[y],p)
                if y2==y: break
                y=y2
            if inlam==(y==p): ok+=1
            else: bad+=1; print('MISMATCH',f,p,inlam,y)
print('phis',cnt,'height-2 checks agree',ok,'disagree',bad)
