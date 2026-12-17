"""brief375 ffanat375.py — anatomy of flat full points over the meet (SAMPLES ONLY): for every banked model with a
cycle and HU_{k-1}, over the shortest (hence chordless) cycle with meet t: which points r with F(t,r) <= t and
F(r,top) = top exist, by height, and whether some is a cycle line, a cycle row, below a cycle line, or t itself."""
import sys, json, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss, verify375
for fn in sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/s3[5-7]*.json')):
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    if 'F' not in m: continue
    k = m['k']; res, S, info = verify375.check(m['sets'], m['F'], k, f'HU{k-1}')
    if not info or not res[f'HU{k-1}']: continue
    L = ss.Lat(m['sets']); F = m['F']; le = L.le; h = L.rank; top = L.top; t = info['meet']
    ff = [r for r in range(L.n) if le[F[t][r]][t] and F[r][top] == top]
    lines = info['lam']; cyc = info['cycle']
    print(os.path.basename(fn), 'k', k, 'len', len(cyc), 'h t', h[t], '#ff', len(ff), 'heights', sorted(set(h[r] for r in ff)),
          'line', any(r in lines for r in ff), 'row', any(r in cyc for r in ff), 'below a line', any(any(le[r][l] for l in lines) for r in ff),
          'h=k below a line', any(h[r] == k and any(le[r][l] for l in lines) for r in ff), 't full', F[t][top] == top, flush=True)
