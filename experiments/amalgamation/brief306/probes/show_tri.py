"""Show a stored phi with its Lam and the triangle (free analysis)."""
import sys, json, glob
A='/home/user/mordor/experiments/amalgamation'
fn, idx = sys.argv[1], int(sys.argv[2])
D=json.load(open(A+'/'+fn)); items = D if isinstance(D,list) else [D]
if isinstance(D,dict) and 'models' in D: items=D['models']
for d in items:
    sets=d['sets']; n=len(sets)
    le=[[(sets[i]&~sets[j])==0 for j in range(n)] for i in range(n)]
    order=sorted(range(n),key=lambda i:bin(sets[i]).count('1')); h=[0]*n
    for j in order: h[j]=max([h[i]+1 for i in range(n) if i!=j and le[i][j]] or [0])
    bot=order[0]; top=order[-1]; phi=d['F'][bot]
    hi=[y for y in range(n) if h[y]>2]
    R={top}; st=[top]; par={top:None}
    while st:
        u=st.pop()
        for w in hi:
            if w not in R and le[phi[u]][w] and le[w][u]: R.add(w); st.append(w); par[w]=u
    Lam={}
    for u in R:
        for p in range(n):
            if h[p]<=2 and le[phi[u]][p] and le[p][u]: Lam.setdefault(p,[]).append(u)
    print('n',n,'H',h[top])
    for y in range(n): print(f'  {y}: set={bin(sets[y])} h={h[y]} phi={phi[y]} {"Reach" if y in R else ""} {"Z" if phi[y]==bot else ""}')
    print('Lam', {p:sorted(v) for p,v in Lam.items()})
    break
