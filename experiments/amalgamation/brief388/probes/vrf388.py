"""brief388 brute force (own code, written from the statements) on stored models, exact over simple cycles.
For each simple cycle V of rows with J = join of lines != top (a candidate counterexample to JoinTop), report which
hypotheses hold on V:
  HU0      : F(bot,B) != bot for every B with h B >= k+2.
  JTM      : HT at t (F(t,B) not <= t) at every high B >= lam_c, for every V-edge c -> e and atom t <= c ^ e ^ u.
  JTMt     : the same above lam_e.         JTMb : the same above lam_c v lam_e (mutant).
  HO       : HingeOut: for every V-edge c -> e, atom t <= c ^ e ^ u, every T >= lam_c v lam_e with F(t,T) <= T:
             e <= F(t,T) v t   (the conclusion of hingeK at that edge, at every prefixed bound).
  HOtop    : HingeOut at T = top only (e <= F(t,top) v t: edge_le_hubImage's conclusion) (mutant).
  HOJ      : HingeOut only at the T that are >= J (mutant: only bounds of all lines).
  HOW      : hinge column output (hingeK_gen_w at s = t, L0 = lam_c, b = e, T = U_ce = least F_t-prefixed bound of
             lam_c v lam_e): some high w in [lam_c, U_ce] with F(t,w) <= lam_c and t < F(t,w) v t <= e.
  JTMU     : HT at t only on the hinge region: high B with lam_c <= B <= U_ce (JTMU => HOW => HO).
  JTMUe    : HT at t only on [lam_c, lam_c v lam_e] (mutant of JTMU).   JTMU4 : JTMU at height-(k+2) columns only.
  LP       : HT at t only at P_c, the last descent point of row c above height k+1 (F(c,P_c) = lam_c): one column per edge.
  HJ       : F(bot,B) != bot only for high B >= J (HU_0 above the join of the lines).
  HB       : hub hinge outputs: for every V-edge c -> e and every T >= lam_c v lam_e with F(bot,T) <= T,
             e ^ F(bot,T) != bot (hub_meet's conclusion at T).
  CH       : chordless (the V-edges are exactly the cycle edges).
  JD       : HT at every trace atom t of V only at the high points of the F_t-descent from T_joint (a joint place).
  JDJ      : the same on the F_t-descent from J.   JDb = JD and JTMb.   JDO = JD and HO.
  JDu      : JD only at descent points >= t (HT-up form).   JDOu = JDu and HO.
Also: T_joint = least T >= J with F(t,T) <= T for all trace atoms t of V (atoms <= u below a row of V).
usage: python3 -I vrf388.py model.json ..."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
def load(fn):
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    return ss.Lat(m['sets']), m['F'], int(m.get('k', 2))
def check(L, F, k, maxcyc=20000, verbose=True, name=''):
    n = L.n; le = L.le; h = L.rank; top = L.top; J2 = L.join; M = L.meet
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    def lam(q):
        z = top
        for _ in range(n + 2):
            if h[z] <= k + 1: return z
            z = F[q][z]
        return None
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [x for x in X if x != c and le[x][lam(c)] and lam(x) != lam(c)] for c in X}
    u = F[0][top]
    atoms = [t for t in range(n) if h[t] == 1]
    high = [B for B in range(n) if h[B] >= k + 2]
    HU0 = all(F[0][B] != 0 for B in high)
    pin = lambda t, B: le[F[t][B]][t]
    cyc = []
    def dfs(path):
        for x in E[path[-1]]:
            if x == path[0] and len(path) > 1: cyc.append(list(path))
            elif x > path[0] and x not in path and len(cyc) < maxcyc: dfs(path + [x])
    for s0 in X: dfs([s0])
    out = []
    for V in cyc:
        Vs = set(V); Jt = 0
        for c in V: Jt = J2[Jt][lam(c)]
        if Jt == top: continue
        ed = [(c, e) for c in V for e in E[c] if e in Vs]
        tme = [(c, e, t) for (c, e) in ed for t in atoms if le[t][c] and le[t][e] and le[t][u]]
        r = {'V': V, 'J': Jt, 'CH': len(ed) == len(V), 'HU0': HU0}
        r['JTM'] = not any(pin(t, B) for (c, e, t) in tme for B in high if le[lam(c)][B])
        r['JTMt'] = not any(pin(t, B) for (c, e, t) in tme for B in high if le[lam(e)][B])
        r['JTMb'] = not any(pin(t, B) for (c, e, t) in tme for B in high if le[J2[lam(c)][lam(e)]][B])
        def ho(c, e, t, T): return not (le[J2[lam(c)][lam(e)]][T] and le[F[t][T]][T]) or le[e][J2[F[t][T]][t]]
        r['HO'] = all(ho(c, e, t, T) for (c, e, t) in tme for T in range(n))
        r['HOtop'] = all(ho(c, e, t, top) for (c, e, t) in tme)
        r['HOJ'] = all(ho(c, e, t, T) for (c, e, t) in tme for T in range(n) if le[Jt][T])
        def U(c, e, t):
            P = [T for T in range(n) if le[J2[lam(c)][lam(e)]][T] and le[F[t][T]][T]]
            T0 = min(P, key=lambda T: h[T]); assert all(le[T0][T] for T in P); return T0
        def how(c, e, t):
            T0 = U(c, e, t)
            return any(le[lam(c)][w] and le[w][T0] and h[w] >= k + 2 and le[F[t][w]][lam(c)] and J2[F[t][w]][t] != t and le[J2[F[t][w]][t]][e] for w in range(n))
        r['HOW'] = all(how(c, e, t) for (c, e, t) in tme)
        r['JTMU'] = not any(pin(t, B) for (c, e, t) in tme for B in high if le[lam(c)][B] and le[B][U(c, e, t)])
        r['JTMUe'] = not any(pin(t, B) for (c, e, t) in tme for B in high if le[lam(c)][B] and le[B][J2[lam(c)][lam(e)]])
        r['JTMU4'] = not any(pin(t, B) for (c, e, t) in tme for B in high if h[B] == k + 2 and le[lam(c)][B] and le[B][U(c, e, t)])
        def P(c):
            z = top; prev = None
            for _ in range(n + 2):
                if h[z] <= k + 1: return prev
                prev = z; z = F[c][z]
        r['LP'] = not any(pin(t, P(c)) for (c, e, t) in tme)
        r['HJ'] = all(F[0][B] != 0 for B in high if le[Jt][B])
        r['HB'] = all(M[e][F[0][T]] != 0 for (c, e) in ed for T in range(n) if le[J2[lam(c)][lam(e)]][T] and le[F[0][T]][T])
        tr = sorted(set(t for c in V for t in atoms if le[t][c] and le[t][u]))
        jp = [T for T in range(n) if le[Jt][T] and all(le[F[t][T]][T] for t in tr)]
        r['Tjoint'] = min(jp, key=lambda T: h[T])
        def dpts(t, T0):
            out_, z = [], T0
            for _ in range(n + 2):
                out_.append(z)
                if F[t][z] == z: break
                z = F[t][z]
            return out_
        r['JD'] = not any(pin(t, B) for t in tr for B in dpts(t, r['Tjoint']) if h[B] >= k + 2)
        r['JDJ'] = not any(pin(t, B) for t in tr for B in dpts(t, Jt) if h[B] >= k + 2)
        r['JDu'] = not any(pin(t, B) for t in tr for B in dpts(t, r['Tjoint']) if h[B] >= k + 2 and le[t][B])
        r['JDOu'] = r['JDu'] and r['HO']
        r['JDb'] = r['JD'] and r['JTMb']
        r['JDO'] = r['JD'] and r['HO']
        r['tme'] = sorted(set((c, e, t) for (c, e, t) in tme))
        out.append(r)
    if verbose and out:
        keys = ('HU0', 'HJ', 'HB', 'JTM', 'JTMt', 'JTMb', 'JTMU', 'JTMUe', 'JTMU4', 'LP', 'HOW', 'HO', 'HOtop', 'HOJ', 'JD', 'JDJ', 'JDb', 'JDO', 'JDu', 'JDOu', 'CH')
        print(f'== {name} u={u} h(u)={h[u]} rows={len(X)} simple cycles={len(cyc)} with J!=top: {len(out)}')
        for key in keys:
            print(f'   {key:6s} holds on {sum(1 for r in out if r[key])}/{len(out)}', end='')
        print()
        for r in out[:6]:
            print('   ', {kk: (int(vv) if isinstance(vv, bool) else vv) for kk, vv in r.items() if kk != 'tme'}, 'trace-meet edges', r['tme'])
    return out
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        try:
            L, F, k = load(fn)
        except Exception as ex:
            print('skip', fn, ex); continue
        if k != 2: continue
        check(L, F, k, name=fn.split('/')[-1], verbose=True)
