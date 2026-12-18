"""brief377 pointer377.py — SAMPLES / BANK REPLAY (not evidence). For each banked HU_{k-1} cycle model (k = 2, 3):
shortest cycle C (BFS, as vrf375), meet t, lines; T = least F_t-prefixed element above all lines of C (exists:
meet of all such, checked); D = F(t, T) v t (PointerCycle's D); whether D is flat over t (F(t, D) <= t) and full
(F(D, top) = top); same with the core's lines.  usage: python3 pointer377.py"""
import json, glob, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict375')
import separator_stages as ss, vrf375

def pointer(sets, F, k):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join
    r = vrf375.run(sets, F, k)
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
    out = {}
    for name, rows in (('short', r['shortest']), ('core', r['core'])):
        if not rows: continue
        t = rows[0]
        for q in rows: t = L.meet[t][q]
        lines = sorted({lam(q) for q in rows})
        up = [w for w in range(n) if all(le[l][w] for l in lines) and le[F[t][w]][t] is False and le[F[t][w]][w]] + \
             [w for w in range(n) if all(le[l][w] for l in lines) and le[F[t][w]][w]]
        up = sorted(set(up))
        T = up[0]
        for w in up: T = L.meet[T][w]
        assert T in up
        D = jn[F[t][T]][t]
        out[name] = dict(t=t, ht=h[t], T=T, hT=h[T], D=D, hD=h[D], D_flat=le[F[t][D]][t], D_full=F[D][top] == top,
                         D_bridge=le[F[t][D]][t] and F[D][top] == top)
    return r, out

if __name__ == '__main__':
    tot = {}
    for fn in sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json')):
        if fn.endswith('index.json'): continue
        try: M = json.load(open(fn))
        except Exception: continue
        for m in (M if isinstance(M, list) else [M]):
            if not isinstance(m, dict) or 'F' not in m or m.get('k') not in (2, 3) or len(m['sets']) > 80: continue
            r, out = pointer(m['sets'], m['F'], m['k'])
            if not r['core'] or not r['HU'][m['k'] - 1]: continue
            print(fn.split('/')[-1], 'k', m['k'], out, flush=True)
            for nm, o in out.items():
                key = (m['k'], nm); a = tot.setdefault(key, [0, 0]); a[0] += o['D_bridge']; a[1] += 1
    print('D flat-and-full (bridge over t):', tot)
