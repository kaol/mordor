"""§34.3z⁴³⁰ worker brute force: vrf429t.check plus h(u), F(u,top) = top for u = F(bot,top), and the reduction
pieces: AU (some flat z with u <= a(z)), TopCore."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
from vrf429t import check as c429
def check(m):
    r = c429(m); L = load(m); F, le, h, n, bot, top = L['F'], L['le'], L['h'], L['n'], L['bot'], L['top']
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    u = F[bot][top]
    flat = [z for z in range(n) if le[z][a(bot)] or F[bot][z] == bot]
    r.update(hu=h[u], UF=F[u][top] == top, AU=any(le[u][a(z)] for z in flat), u_flat=u in flat)
    sig = {int(k): v for k, v in (m.get('sigma') or {}).items()}
    if sig:                                    # XE on the encoder's chosen cycle (sigma), not the induced one
        def mt(x, y):
            lb = [z for z in range(n) if le[z][x] and le[z][y]]; return next(z for z in lb if all(le[w][z] for w in lb))
        HT = lambda s_: all(not le[F[s_][B]][s_] for B in range(n) if h[B] >= 4 and le[s_][B])
        eat = {mt(c, sig[c]) for c in sig}
        r.update(sigma_perm=sorted(sig) == sorted(m['S']) == sorted(sig.values()), XE_sigma=all(HT(t) for t in eat))
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p, check(m))
