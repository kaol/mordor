"""§34.3z⁴⁰⁹ brute force for the hinge-output forms (written from the statements; lattice from verdict405/vrf405.load).
For a model and S: every x with F(x,J) <= x, J !<= x, and for each restriction R whether every hinge output
(edge p -> c in S, lam_c !<= lam_p, atom t <= p ^ c, T >= lam_p v lam_c, F(t,T) <= T  =>  c <= F(t,T) v t) inside R holds."""
import json, sys
sys.path.insert(0, '../verdict405'); from vrf405 import load
R = {'all': lambda T, x, J, p, c, L: True, 'top': lambda T, x, J, p, c, L: T == L['top'],
     'geJ': lambda T, x, J, p, c, L: L['le'][J][T], 'eqJ': lambda T, x, J, p, c, L: T == J,
     'gex': lambda T, x, J, p, c, L: L['le'][x][T], 'eqx': lambda T, x, J, p, c, L: T == x,
     'lexJ': lambda T, x, J, p, c, L: L['le'][T][L['join'](x, J)], 'lex': lambda T, x, J, p, c, L: L['le'][T][x],
     'cnotx': lambda T, x, J, p, c, L: not L['le'][c][x], 'pnotx': lambda T, x, J, p, c, L: not L['le'][p][x]}
def check(m, S):
    L = load(m); F, le, h, n, lam, jn = L['F'], L['le'], L['h'], L['n'], L['lam'], L['join']
    assert all(any(e in S for e in L['E'][c]) for c in S), 'S successor-closed'
    assert all(not le[F[0][B]][0] for B in range(n) if h[B] >= 4), 'HU_0'
    J = 0
    for c in S: J = jn(J, lam(c))
    xs = [x for x in range(n) if le[F[x][J]][x] and not le[J][x]]
    outs = [(t, p, c, T) for t in range(n) if h[t] == 1 for p in S for c in S
            if c != p and le[c][lam(p)] and lam(c) != lam(p) and not le[lam(c)][lam(p)] and le[t][p] and le[t][c]
            for T in range(n) if le[lam(p)][T] and le[lam(c)][T] and le[F[t][T]][T]]
    res = {}
    for name, r in R.items():
        res[name] = [x for x in xs if all(le[c][jn(F[t][T], t)] for (t, p, c, T) in outs if r(T, x, J, p, c, L))]
    return dict(J=J, xs=xs, n_outputs=len(outs), BJ_counterexample_x_with_outputs_holding=res)
if __name__ == '__main__':
    d = json.load(open(sys.argv[1])); m = d[int(sys.argv[3])] if isinstance(d, list) else d
    print(check(m, json.loads(sys.argv[2])))
