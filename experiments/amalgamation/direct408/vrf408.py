"""§34.3z⁴⁰⁸ brute force for the BJ ablations (statements written here; lattice from verdict405/vrf405.load).
Given a model and S, lists every x with F(x,J) <= x, J !<= x, and which ablated HT hypotheses hold for that x."""
import json, sys
sys.path.insert(0, '../verdict405'); from vrf405 import load
def check(m, S):
    L = load(m); F, le, h, n, bot = L['F'], L['le'], L['h'], L['n'], L['bot']
    J = bot
    for c in S: J = L['join'](J, L['lam'](c))
    tr = [t for t in range(n) if h[t] == 1 and any(le[t][c] for c in S)]
    hiB = lambda t: [B for B in range(n) if h[B] >= 4 and le[t][B]]
    ok = lambda t, B: not le[F[t][B]][t]
    HU0 = all(ok(bot, B) for B in hiB(bot))
    out = []
    for x in range(n):
        if not (le[F[x][J]][x] and not le[J][x]): continue
        Bx = L['join'](x, J)
        out.append(dict(x=x, hx=h[x], x_le_J=le[x][J],
            ZB0=all(ok(t, B) for t in tr for B in hiB(t)),
            ZBc=all(ok(t, B) for t in tr for B in hiB(t) if le[J][B]),
            ZBx=all(ok(t, Bx) for t in tr if Bx in hiB(t)),
            ZBo=all(ok(t, B) for t in tr if not le[t][x] for B in hiB(t)),
            ZBi=all(ok(t, B) for t in tr if le[t][x] for B in hiB(t)),
            ZBd=all(ok(t, B) for t in tr for B in hiB(t) if le[B][x]),
            ZBe=all(ok(t, B) for t in tr for B in hiB(t) if le[B][x] and le[B][J]),
            ZBu=all(ok(t, B) for t in tr for B in hiB(t) if le[B][Bx]),
            ZBm=all(ok(t, B) for t in tr if le[t][x] and any(le[t][c] and not le[c][x] for c in S) for B in hiB(t))))
    return dict(HU0=HU0, J=J, trace=tr, xs=out)
if __name__ == '__main__':
    m = json.load(open(sys.argv[1])); S = json.loads(sys.argv[2])
    if isinstance(m, list): m = m[int(sys.argv[3])]
    print(check(m, S))
