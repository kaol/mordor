"""print rows of Z: lambda, exit, D_p, colours below, for one model"""
import sys, json
sys.path.insert(0, sys.path[0]); from kan import analyse, load
m = load(sys.argv[1])[int(sys.argv[2]) if len(sys.argv) > 2 else 0]
A = analyse(m['sets'], m['F']); L = A['L']; le, h, phi = A['le'], A['h'], A['phi']
nm = lambda x: f"{x}{{{','.join(str(i) for i in range(64) if L.S[x] >> i & 1)}}}"
print('cols', A['cols'], 'fixed', A['fixed'], 'hcs', sorted(A['hcs']))
for x in sorted(A['Z'], key=lambda x: (h[x], x)):
    lm = A['lam'][x]
    print(f" row {nm(x)} h{h[x]} lam={nm(lm) if lm is not None else None} h{h[lm] if lm is not None else '-'} inZ={lm in A['Z']} exit={phi[lm] if lm is not None else '-'} cols<= {[c for c in A['cols'] if le[c][lm]] if lm is not None else '-'} Dp={A['dp'](x)} desc={A['desc'](x)}")
print('phi of low non-Z:', {nm(y): phi[y] for y in range(A['n']) if h[y] <= 2 and y not in A['Z']})
print('phi of high:', {y: phi[y] for y in range(A['n']) if h[y] > 2})
