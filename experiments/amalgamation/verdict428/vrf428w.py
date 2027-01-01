"""§34.3z⁴²⁸ worker's independent brute force for brief run 69's statements (from the statements, not lib428).
For a stored model (sets, F, S, sigma): HU_1, the simple cycle, J_C, edge atoms m_i, and
  T*   = least w >= J_C with F(m_i, w) <= w for all i
  JSA  = some flat z with T* <= F(a z, T*);  JSAR = same with z <= a(z)
  JPA  = some flat z with J_C <= F(a z, J_C)
  AUR  = every m_i <= some flat z with z <= a(z);   AUA = every m_i <= a(z) for some flat z
  TY   = some flat z with z <= a(z) and J_C v y <= F(y, T_y), y = a(z)
  TOP  = J_C = top;  TopCore = some flat z with F(a z, top) = top
  plus HDX / CGS from vrf427w."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict428')
from vrf405 import load
import vrf427w

def check(m):
    L = load(m); F, le, h, n, R, a, lam, jn, bot, top = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot'], L['top']
    sets = m['sets']
    hu1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B])
    sig = {int(k): v for k, v in m['sigma'].items()}
    cyc = [m['S'][0]]
    while sig[cyc[-1]] != cyc[0]: cyc.append(sig[cyc[-1]])
    assert sorted(cyc) == sorted(m['S']), 'not one simple cycle'
    E = L['E']; assert all(sig[c] in E[c] for c in cyc), 'not row-graph edges'
    meet = lambda x, y: next(z for z in range(n) if sets[z] == (sets[x] & sets[y]))
    N = len(cyc); at = [meet(cyc[i], cyc[(i + 1) % N]) for i in range(N)]
    J = bot
    for c in cyc: J = jn(J, lam(c))
    least = lambda cand: [w for w in cand if all(le[w][u] for u in cand)][0]
    Ts = least([w for w in range(n) if le[J][w] and all(le[F[mi][w]][w] for mi in at)])
    def T(y): return least([w for w in range(n) if le[jn(J, y)][w] and le[F[y][w]][w]])
    R1 = sorted(R[1]); rise = [z for z in R1 if le[z][a(z)]]
    r = dict(HU1=hu1, N=N, TOP=(J == top), Jh=h[J], Tsh=h[Ts], Ts_top=(Ts == top),
             JSA=any(le[Ts][F[a(z)][Ts]] for z in R1), JSAR=any(le[Ts][F[a(z)][Ts]] for z in rise),
             JPA=any(le[J][F[a(z)][J]] for z in R1),
             AUR=all(any(le[mi][z] for z in rise) for mi in at), AUA=all(any(le[mi][a(z)] for z in R1) for mi in at),
             TY=any(le[jn(J, a(z))][F[a(z)][T(a(z))]] for z in rise),
             TopCore=any(F[a(z)][top] == top for z in R1))
    w7 = vrf427w.check(m); r.update(HDX=w7['HDX'], HDA=w7['HDA'])
    r['CGS'] = any(le[J][a(y)] for y in R[2])
    return r

if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], check(m))
