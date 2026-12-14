"""brief run 43, replay_k3.py — independent brute-force replay of the k = 3 LH2/G2 models (no SAT):
monotone F in both arguments; each line lam_i = c_i v c_{i+1} is the FIRST landing of row c_i (descent from top, earlier
points of height > k+1); lam_i closed for F(c_i, .) (hence for F(x, .), x <= c_i) and F(c_i, lam_i) <= lam_i; the cycle is a
chordless cycle of the exit-up digraph among ALL height-k rows x with x < lam_x (edge c -> e iff e <= lam_c, lam_e != lam_c);
HT (no B of height >= k+2 with F(t,B) <= t) at every t of height <= k (global) and on the down-set of the rows;
also reports the a-side (Ta: no y of height >= k+2 with y <= F(t, y)), the stages R_j, width.
usage: python3 replay_k3.py MODELS.json"""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
from rstages import stages
from bank import width
for md in json.load(open(sys.argv[1])):
    if md['col'] in ('LH2', 'G2', 'M2', 'Em2'): print('skip (no first-landing clause):', md['col'], md['cycle']); continue
    L = ss.Lat(md['sets']); F = md['F']; k = md['k']; n = L.n; le = L.le; h = L.rank; jn = L.join; top = L.top
    cyc = md['cycle']; m = len(cyc)
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]]
    def land(x):
        v = top; seen = []
        while h[v] > k + 1 and v not in seen: seen.append(v); v = F[x][v]
        return v if h[v] <= k + 1 else None
    lam = {x: land(x) for x in range(n) if h[x] == k}
    X = [x for x in lam if lam[x] is not None and le[x][lam[x]] and lam[x] != x]
    succ = {c: [e for e in X if e != c and le[e][lam[c]] and lam[e] != lam[c]] for c in X}
    assert all(c in X for c in cyc)
    for i in range(m):
        c, e = cyc[i], cyc[(i + 1) % m]
        assert lam[c] == jn[c][e] and h[lam[c]] == k + 1
        assert succ[c] and set(succ[c]) & set(cyc) == {e}, (c, succ[c])      # exactly one successor inside: chordless
        for A in range(n):
            if le[A][jn[F[c][A]][lam[c]]]: assert le[A][lam[c]]
        assert le[F[c][lam[c]]][lam[c]]
    s = cyc[0]
    for c in cyc: s = L.meet[s][c]
    HT = lambda t: not any(le[F[t][B]][t] for B in range(n) if h[B] >= k + 2)
    Ta = lambda t: not any(le[y][F[t][y]] for y in range(n) if h[y] >= k + 2)
    below = [t for t in range(n) if any(le[t][c] for c in cyc)]
    st = stages(L, F); inR = lambda z, i: st[z] is not None and st[z] <= i
    print(md['col'], md['args'], '#', md['idx'], 'n', n, 'H', L.height, 'width', width(L), 'k', k, 'cycle', cyc, 'lines', [lam[c] for c in cyc],
          'meet', s, 'h(meet)', h[s], '| HT global h<=k:', all(HT(t) for t in range(n) if h[t] <= k), 'HT on down-set:', all(HT(t) for t in below),
          '| Ta on down-set:', all(Ta(t) for t in below), 'Ta fails at', [t for t in below if not Ta(t)][:12],
          '| |X|', len(X), 'out-degrees in cycle', [len(succ[c]) for c in cyc], '| top in R_{k+1}:', inR(top, k + 1),
          'R_{k+1} tight:', all(h[z] <= k + 1 for z in range(n) if inR(z, k + 1)), 'rows in R_k:', [inR(c, k) for c in cyc], flush=True)
