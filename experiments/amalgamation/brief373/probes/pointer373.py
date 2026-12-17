"""Brief run 47 (brief373): brute-force evaluator of the POINTER normal form, written from the statements (not from
ej3/tg3). Used (a) as the bank replay / anatomy run (samples only) and (b) as the independent re-check of every SAT model
of probes/ej373.py.

Setting. Level k. Height-k rows q with q < lam(q) (lam = first element of height <= k+1 on the descent (F q)^i top).
Edge c -> e iff e != c, e <= lam(c), lam(e) != lam(c). Z = (z_0..z_{m-1}) a chordless simple cycle with t = meet Z of
height k-2. Lines L_i = lam(z_i); em_i = z_i ^ z_{i+1}; triple at i: em_i = em_{i+1} (middle row z_{i+1}).
phi = F t. LineGap hypothesis (LH): no high y (h y >= k+2) above some line L_i with phi(y) <= t.
  T      least phi-prefixed element above all lines;  D = phi(T) v t.
  U+_i   least phi-prefixed above L_i, L_{i+1};       U-_i = U+_{i-1}.
  Om+_i  = {w : L_i <= w <= U+_i, h w >= k+2, phi w <= L_i};  Om-_i likewise with U-_i.
  Psi+_i = {phi w v t : w in Om+_i}  (paper: subset of (t, z_{i+1}] below D);  Psi-_i (subset of (t, z_i] below D).
  Row z_j is a D-row if z_j <= D. Paper: a non-D row has Psi+_{j-1} u Psi-_j = {psi_j}, h psi_j = k-1.
  Pointer z_j -> z_{j-1} iff psi_j != em_{j-1};  z_j -> z_{j+1} iff psi_j != em_j  (z_j <= phi T v neighbour).
  PEAK(l): z_l, z_{l+1} non-D, psi_l != em_l and psi_{l+1} != em_l (mutual pointers across line L_l).
  SINK(j): non-D row with no pointer (psi_j = em_{j-1} = em_j: a triple middle row).
Statuses printed per cycle (candidate failure = the statement is FALSE on this cycle):
  PK  NoPeak: no PEAK line.                                                     (lead, programme A)
  PX  mutant of PK: every line L_l has some w in Om-_l u Om+_l with phi w <= em_l (non-D condition dropped).
  ED  mutant (EdgeD): every non-free edge meet em_l <= D.
  SW  SinkWitness: at every SINK row z_j (triple point x = em_j), HT-up fails at x (some high y >= x, F(x,y) <= x).
                                                                                (programme B)
  NF  normal-form self-check (paper theorem): if LH holds, a PEAK or a SINK exists. 'NF False' = paper proof wrong.
usage: python3 pointer373.py FILE.json ...   (model files: dict or list of dicts with sets, F, k)"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss


def analyse(sets, F, k, maxlen=7, quiet=False):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet; jn = L.join
    # monotonicity check of F (both arguments)
    for x in range(n):
        for y in range(n):
            for x2 in range(n):
                if le[x][x2]:
                    assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'F not monotone'

    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
        return None
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: {e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)} for c in X}
    cyc = []

    def dfs(p):
        for e in E[p[-1]]:
            if e == p[0] and len(p) >= 3:
                if all(p[j] not in E[p[i]] for i in range(len(p)) for j in range(len(p)) if j not in (i, (i + 1) % len(p))):
                    cyc.append(list(p))
            elif e > p[0] and e not in p and len(p) < maxlen: dfs(p + [e])
    for s in X: dfs([s])
    res = []
    for Z in cyc:
        m = len(Z); t = Z[0]
        for q in Z: t = mt[t][q]
        if h[t] != k - 2: continue
        phi = lambda y: F[t][y]
        Ls = [lam(q) for q in Z]
        LH = not any(le[phi(y)][t] for y in range(n) if h[y] >= k + 2 and any(le[l][y] for l in Ls))
        em = [mt[Z[i]][Z[(i + 1) % m]] for i in range(m)]
        triples = [i for i in range(m) if em[i] == em[(i + 1) % m]]

        def lpp(bs):
            r = top
            for y in range(n):
                if all(le[b][y] for b in bs) and le[phi(y)][y]: r = mt[r][y]
            assert le[phi(r)][r]
            return r
        T = lpp(Ls); D = jn[phi(T)][t]
        rec = dict(Z=Z, lines=Ls, t=t, em=em, triples=triples, LH=LH, T=T, D=D, hT=h[T])
        if not LH:
            res.append(rec); continue
        Up = [lpp([Ls[i], Ls[(i + 1) % m]]) for i in range(m)]
        Om = {}
        for i in range(m):
            for sg, U in (('+', Up[i]), ('-', Up[(i - 1) % m])):
                Om[i, sg] = [w for w in range(n) if le[Ls[i]][w] and le[w][U] and h[w] >= k + 2 and le[phi(w)][Ls[i]]]
                assert Om[i, sg], ('empty Omega', i, sg)
        Psi = {key: sorted({jn[phi(w)][t] for w in ws}) for key, ws in Om.items()}
        # paper checks on Psi
        for i in range(m):
            for p in Psi[i, '+']: assert p != t and le[t][p] and le[p][Z[(i + 1) % m]] and le[p][D], ('Psi+', i, p)
            for p in Psi[i, '-']: assert p != t and le[t][p] and le[p][Z[i]] and le[p][D], ('Psi-', i, p)
        Drow = [le[Z[j]][D] for j in range(m)]
        psi = {}
        for j in range(m):
            S = set(Psi[(j - 1) % m, '+']) | set(Psi[j, '-'])
            if not Drow[j]:
                assert len(S) == 1 and h[next(iter(S))] == k - 1, ('non-D row with two psi', j, S)
                psi[j] = next(iter(S))
        back = {j: psi[j] != em[(j - 1) % m] for j in psi}      # z_j <= phi T v z_{j-1}
        fwd = {j: psi[j] != em[j] for j in psi}                 # z_j <= phi T v z_{j+1}
        dom = lambda a, b: le[a][jn[phi(T)][b]]
        for j in psi:                                            # arrow lemma check
            if back[j]: assert dom(Z[j], Z[(j - 1) % m]), ('arrow back', j)
            if fwd[j]: assert dom(Z[j], Z[(j + 1) % m]), ('arrow fwd', j)
        peaks = [l for l in range(m) if l in psi and (l + 1) % m in psi and fwd[l] and back[(l + 1) % m]]
        sinks = [j for j in psi if not back[j] and not fwd[j]]
        third = {}
        for l in peaks:
            p = jn[psi[l]][psi[(l + 1) % m]]
            third[l] = dict(p=p, hp=h[p], lam_le_phiT_em=le[Ls[l]][jn[phi(T)][em[l]]], free=em[l] == t)
        PX = all(any(le[phi(w)][em[l]] for w in Om[l, '+'] + Om[l, '-']) for l in range(m))
        ED = all(le[em[l]][D] for l in range(m) if em[l] != t)

        def ht_up_fails(x):
            return [y for y in range(n) if h[y] >= k + 2 and le[x][y] and le[F[x][y]][x]]
        valleys = [j for j in range(m) if j in psi and (j + 1) % m in psi and psi[j] == em[j] and psi[(j + 1) % m] == em[j]
                   and em[j] != em[(j - 1) % m] and em[j] != em[(j + 1) % m]]
        htfail = {x: bool(ht_up_fails(x)) for x in set(em)}
        SW = all(ht_up_fails(em[j]) for j in sinks)
        NF = bool(peaks or sinks)
        rec.update(Drow=Drow, psi={Z[j]: (psi[j], h[psi[j]]) for j in psi}, ptr={Z[j]: ('<' if back[j] else '') + ('>' if fwd[j] else '') for j in psi},
                   peaks=[(Z[l], Z[(l + 1) % m]) for l in peaks], third=third, sinks=[Z[j] for j in sinks],
                   sinkx=[em[j] for j in sinks], valleyx=[em[j] for j in valleys], valleys=[(Z[j], Z[(j + 1) % m]) for j in valleys], htfail=htfail,
                   PK=not peaks, PX=PX, ED=ED, SW=SW, NF=NF)
        res.append(rec)
    return res


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]
        for M in Ms:
            k = M.get('k')
            for r in analyse(M['sets'], M['F'], k):
                if not r['LH']:
                    print(fn.split('/')[-1][:40], M.get('col', ''), 'Z', r['Z'], 't', r['t'], 'triples', r['triples'], 'LH False (LineGap hypothesis fails)')
                    continue
                print(fn.split('/')[-1][:40], M.get('col', ''), 'k', k, 'Z', r['Z'], 't', r['t'], 'em', r['em'], 'triples', r['triples'], 'hT', r['hT'],
                      '| Drow', r['Drow'], 'psi', r['psi'], 'ptr', r['ptr'], 'peaks', r['peaks'], r['third'], 'sinks', r['sinks'], 'valleys', r['valleys'], 'HTfail@', r['htfail'],
                      '| PK', r['PK'], 'PX', r['PX'], 'ED', r['ED'], 'SW', r['SW'], 'NF', r['NF'])
