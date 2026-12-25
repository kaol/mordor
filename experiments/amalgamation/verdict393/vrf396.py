"""§34.3z³⁹³ vrf396.py = vrf394.py + Q_t (least F_t-prefixed bound of the lines of the S-rows above t), the output at Q_t (HOQ),
D_t = F(t,Q_t) v t, Pi = join of the edge atoms, cap(t) <=> h(D_t v Pi) <= 3, min1, monotonicity. vrf394.py: brute-force check of triangle-world models (independent of the solvers).
argv: model json (list or dict) [idx filter] [S as comma list, for dumps without S]. For each model with 'S': lines, edges (e != c, e <= lam_c, lam_e != lam_c),
trace atoms t <= u = F(0,top) below an S-row, change edges, edge atoms, carried/head, J; per trace-meet edge: region pin,
hinge output HO at every F_t-prefixed T >= lam_c v lam_e (HOall), and at T = P_t = least F_t-prefixed bound of all lines (HOP)."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
ms = json.load(open(sys.argv[1])); ms = ms if isinstance(ms, list) else [ms]
want = set(int(x) for x in sys.argv[2].split(',')) if len(sys.argv) > 2 else None
Sarg = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else None
for m in ms:
    if want and m.get('idx') not in want: continue
    if Sarg: m['S'] = Sarg
    if m.get('S') is None: continue
    L = ss.Lat(m['sets']); F = m['F']; k = m['k']; n = L.n; top = n - 1; h = L.rank; le = L.le; S = sorted(m['S'])
    J = lambda a, b: L.join[a][b]
    def lam(c):
        x = top
        while h[x] > k + 1: x = F[c][x]
        return x
    def lpb(t, lo):
        x = top
        for T in range(n):
            if le[lo][T] and le[F[t][T]][T]: x = L.meet[x][T]
        assert le[lo][x] and le[F[t][x]][x]; return x
    u = F[0][top]
    Jall = 0
    for c in S: Jall = J(Jall, lam(c))
    E = [(c, e) for c in S for e in S if e != c and le[e][lam(c)] and lam(e) != lam(c)]
    assert all(any(a == c for (a, _) in E) for c in S), 'not successor-closed'
    tr = [t for t in range(n) if h[t] == 1 and le[t][u]]
    ch = [(c, e) for (c, e) in E if not any(le[t][c] and le[t][e] for t in tr)]
    edges = [(c, e, t) for (c, e) in E for t in tr if le[t][c] and le[t][e]]
    eat = sorted({t for (_, _, t) in edges})
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'not monotone'
    succ = {c: [e for (a, e) in E if a == c] for c in S}
    min1 = all(len(succ[c]) == 1 for c in S) and all(any(e == c for (_, e) in E) for c in S)
    Pi = 0
    for t in eat: Pi = J(Pi, t)
    Qd = {}
    for t in eat:
        Jt = 0
        for q in S:
            if le[t][q]: Jt = J(Jt, lam(q))
        Q = lpb(t, Jt); D = J(F[t][Q], t); Qd[t] = Q
        print(f'   atom {t}: J_t {Jt} Q_t {Q} D_t {D} h(D_t) {h[D]} cap {h[J(D, Pi)] <= k + 1}')
    print('   min1', min1, 'Pi', Pi, 'h(Pi)', h[Pi], 'J != top', Jall != top)
    print(m.get('idx'), 'n', n, 'S', S, 'lines', [lam(c) for c in S], 'J', Jall, 'top', top, 'u', u, 'change', ch, 'edge atoms', eat)
    for (c, e, t) in edges:
        carried = any(p != c and le[t][p] and (p, c) in E for p in S)
        U = lpb(t, J(lam(c), lam(e)))
        pin = [B for B in range(n) if h[B] >= k + 2 and le[lam(c)][B] and le[B][U] and le[F[t][B]][t]]
        hoall = all(le[e][J(F[t][T], t)] for T in range(n) if le[J(lam(c), lam(e))][T] and le[F[t][T]][T])
        P = lpb(t, Jall); hop = le[e][J(F[t][P], t)]
        hoq = le[e][J(F[t][Qd[t]], t)]
        print(f'   ({c},{e},{t}) {"carried" if carried else "HEAD"} pins {pin} HOall {hoall} HOQ {hoq} P_t {P} HOP {hop}')
