"""brief417 gj417.py (samples only): for each FlatGfp witness y (flat, h(a(y)) >= 4) report the join of a(q) over q < y,
its height, and whether the witness is 'explained from below' (that join already high)."""
import sys
exec(open(__file__.replace('gj417.py', 'vrf417.py')).read().split("print('lattice ok")[0])
res = []
for y in sorted(R[1]):
    if h[A[y]] < K + 2: continue
    jb = bot
    for q in range(n):
        if le[q][y] and q != y: jb = JN[jb][A[q]]
    res.append((y, h[y], A[y], h[A[y]], jb, h[jb]))
print(sys.argv[1].split('/')[-1], 'witnesses (y,h,a(y),h,join a(q<y),h):', res, ' explained-from-below:', [r[0] for r in res if r[5] >= K + 2])
