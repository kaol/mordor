"""brief373 verify373: second brute-force check of banked/cex models, written from the statements in brief.md (not
from ej373.py and not sharing code with pointer373.py). Least prefixed points are computed by Kleene iteration
x <- phi(x) v J from J = join of the generators (pointer373 takes the meet of all prefixed upper bounds instead).
For every chordless simple cycle Z (length 3..7) of height-k rows q < lam(q) (lam = first element of height <= k+1 on
the descent of row q from top; edge c -> e iff e != c, e <= lam c, lam e != lam c) with meet t of height k-2 and the
LineGap hypothesis (no high y above a cycle line with F(t, y) <= t), print:
  peaks  lines L_l with z_l, z_{l+1} not <= D and no w in Om-_l u Om+_l with phi w <= em_l
  sinks  rows z_j not <= D with em_{j-1} = em_j and some w in Om-_j with phi w <= em_j
  valleys  edge meets em_j (no triple point) with z_j, z_{j+1} not <= D, em_j hit from both Om-_j and Om+_j
  HTup(x)  whether HT-up holds at x (no high y >= x with F(x, y) <= x)
and the statements: PeakSink (#peaks <= #sinks + 1), PEAK<=SINK (mutant), SinkWitness (HT-up fails at every sink's
triple point), ValleyWitness (mutant: HT-up fails at every valley).
usage: python3 verify373.py FILE.json ...  (dict or list of dicts with sets, F, k)"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss


def kleene_lpp(phi, jn, J):
    x = J
    while True:
        y = jn[phi(x)][J]
        if y == x: return x
        x = y


def check(sets, F, k):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; mt = L.meet; jn = L.join
    out = []

    def lam(q):
        seen = 0; u = top
        while h[u] > k + 1 and seen <= n + 1: u = F[q][u]; seen += 1
        return u if h[u] <= k + 1 else None
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    edge = lambda c, e: c != e and le[e][lam(c)] and lam(e) != lam(c)
    cycles = set()

    def ext(p):
        if len(p) > 7: return
        for e in X:
            if edge(p[-1], e):
                if e == p[0] and len(p) >= 3:
                    m = len(p)
                    if not any(edge(p[i], p[j]) for i in range(m) for j in range(m) if j != (i + 1) % m and j != i):
                        r = p.index(min(p)); cycles.add(tuple(p[r:] + p[:r]))
                elif e not in p and e > p[0]: ext(p + [e])
    for s in X: ext([s])
    for Z in sorted(cycles):
        m = len(Z); t = Z[0]
        for q in Z: t = mt[t][q]
        if h[t] != k - 2: continue
        phi = lambda y: F[t][y]
        Ls = [lam(q) for q in Z]
        if any(le[phi(y)][t] for y in range(n) if h[y] >= k + 2 and any(le[l][y] for l in Ls)): continue
        Jall = Ls[0]
        for l in Ls: Jall = jn[Jall][l]
        T = kleene_lpp(phi, jn, Jall); D = jn[phi(T)][t]
        Up = [kleene_lpp(phi, jn, jn[Ls[i]][Ls[(i + 1) % m]]) for i in range(m)]
        em = [mt[Z[i]][Z[(i + 1) % m]] for i in range(m)]
        nonD = [not le[Z[j]][D] for j in range(m)]

        def hits(i, U, x):   # some w in [L_i, U], h w >= k+2, phi w <= L_i, with phi w <= x
            return any(le[Ls[i]][w] and le[w][U] and h[w] >= k + 2 and le[phi(w)][Ls[i]] and le[phi(w)][x] for w in range(n))
        hm = {i: hits(i, Up[(i - 1) % m], em[i]) for i in range(m)}     # em_i hit from Om-_i
        hp = {i: hits(i, Up[i], em[i]) for i in range(m)}               # em_i hit from Om+_i
        peaks = [l for l in range(m) if nonD[l] and nonD[(l + 1) % m] and not hm[l] and not hp[l]]
        sinks = [j for j in range(m) if nonD[j] and em[(j - 1) % m] == em[j] and hm[j]]
        valleys = [j for j in range(m) if nonD[j] and nonD[(j + 1) % m] and hm[j] and hp[j] and em[(j - 1) % m] != em[j] != em[(j + 1) % m]]
        htup = lambda x: not any(h[y] >= k + 2 and le[x][y] and le[F[x][y]][x] for y in range(n))
        out.append(dict(Z=list(Z), t=t, em=em, T=T, D=D, peaks=[(Z[l], Z[(l + 1) % m]) for l in peaks],
                        sinks=[Z[j] for j in sinks], valleys=[(Z[j], Z[(j + 1) % m]) for j in valleys],
                        PeakSink=len(peaks) <= len(sinks) + 1, PeakLeSink=len(peaks) <= len(sinks),
                        SinkWitness=all(not htup(em[j]) for j in sinks), ValleyWitness=all(not htup(em[j]) for j in valleys)))
    return out


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]
        for M in Ms:
            for r in check(M['sets'], M['F'], M['k']):
                print(fn.split('/')[-1][:44], M.get('col', ''), M.get('idx', ''), r)
