"""§34.3z⁴³² brute force: vrf431.check plus HubInt (some flat z, d <= z <= u, with u <= a(z) or F(z,u) <= z), its a-route
and b-route halves."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load
from vrf431 import check as c431
def check(m):
    r = c431(m); L = load(m); F, le, h, n, bot, top = L['F'], L['le'], L['h'], L['n'], L['bot'], L['top']
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    R1 = {x for x in range(n) if le[x][a(bot)] or F[bot][x] == bot}
    u, d = r['u'], r['d']
    Z = [z for z in R1 if le[d][z] and le[z][u]]
    r.update(HIa=any(le[u][a(z)] for z in Z), HIb=any(le[F[z][u]][z] for z in Z))
    r['HI'] = r['HIa'] or r['HIb']
    return r
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        r = check(m)
        print(p, {k: r.get(k) for k in ('Jtop', 'HU0', 'HU1', 'XE_sigma', 'XDA', 'sigma_cycle', 'sigma_edges', 'hu', 'hd', 'HubStage', 'HI', 'HIa', 'HIb', 'AU', 'BU')})
