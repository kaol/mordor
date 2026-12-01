import json, sys
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation')
import tight_probe as tp
ss = tp.ss
for fn in sys.argv[1:]:
  for M in json.load(open(fn)):
    L = ss.Lat(M['sets']); F = M['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Zs = {z for z in range(n) if phi[z] == bot}; hi = [z for z in range(n) if h[z] > 2]
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lamf(x): return next((z for z in desc(x) if h[z] <= 2), None)
    atoms = [a for a in range(n) if h[a] == 1]
    col = lambda c: c in Zs and any(phi[w] == c for w in range(n))
    c0, tau, m = M['conf']
    fails = []
    if col(c0) and lamf(c0) is None: fails.append('c0 lands')
    if col(tau) and lamf(tau) is None: fails.append('tau lands')
    if m in Zs and sum(col(c) for c in atoms if le[c][m]) >= 2 and lamf(m) is None: fails.append('m lands')
    # the pjm part: if not noZm... dropped. Check also whether others are fine
    print(M['conf'], fails or 'core-consistent?', 'col(c0)', col(c0), 'col(tau)', col(tau))
