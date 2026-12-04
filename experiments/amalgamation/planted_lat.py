"""§34.3z³⁰³ (written by the brief run 23 briefer, copied unchanged apart from this line): lattice corpora.  Delegates to tight_probe.lattices, plus
  planted H M SEED CNT k : a tall lattice of height exactly H with a PLANTED element P of height 2 covering exactly k
      atoms (k >= 3 gives room in |C(m)|, the number of colours below one pair-join).  Construction on K' = H + k - 2
      points: a maximal chain that jumps from one point of P to all of P (so every chain meets P in {}, a singleton or P),
      the k singletons of P, and M random sets each repaired so that it meets P in {}, one point, or all of P; closed
      under intersections.  Every set meets P in {}, a singleton or P, so P covers exactly the k singletons and the
      height is exactly H.  Each lattice is checked (assertion)."""
import random, itertools, sys
sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/separation')
import tight_probe as tp
ss = tp.ss
def planted(H, M, sd, cnt, k):
    rng = random.Random(sd); K = H + k - 2
    for _ in range(cnt):
        pts = list(range(K)); rng.shuffle(pts); P = pts[:k]; Pm = sum(1 << i for i in P)
        fam = {0, (1 << K) - 1, Pm} | {1 << i for i in P}
        acc = 1 << P[0]; fam.add(acc); acc |= Pm; fam.add(acc)
        rest = pts[k:]; rng.shuffle(rest)
        for i in rest: acc |= 1 << i; fam.add(acc)
        for _ in range(M):
            r = rng.getrandbits(K); inter = r & Pm; c = bin(inter).count('1')
            if 2 <= c < k:
                if rng.random() < 0.5: r |= Pm
                else: r = (r & ~Pm) | (1 << rng.choice([i for i in P if inter >> i & 1]))
            fam.add(r)
        ch = True
        while ch:
            ch = False
            for a, b in itertools.combinations(list(fam), 2):
                if a & b not in fam: fam.add(a & b); ch = True
        L = ss.Lat(sorted(fam, key=lambda x: (bin(x).count('1'), x)))
        ip = L.idx[Pm]
        assert L.rank[ip] == 2 and L.height == H and sum(1 for j in range(L.n) if L.le[j][ip] and L.rank[j] == 1) == k
        yield L
# polygon: copied from brief322/probes/planted_lat.py (brief run 29)
def polygon(H, M, sd, cnt, r):
    """brief run 29: `poly H M SEED CNT r` -- height exactly H on K = H points with a PLANTED r-gon of height-2
    elements: points p_0..p_{r-1}, singletons {p_i} and pairs {p_i, p_(i+1 mod r)} in the family, a maximal chain
    {p_0} < {p_0,p_1} < ... adding one point at a time, and M random sets; closed under intersections.  Each pair is a
    height-2 element covering exactly its two singletons (asserted), so an r-cycle of lines is available."""
    rng = random.Random(sd); K = H
    for _ in range(cnt):
        pts = list(range(K)); rng.shuffle(pts); P = pts[:r]
        fam = {0, (1 << K) - 1} | {1 << p for p in P} | {(1 << P[i]) | (1 << P[(i + 1) % r]) for i in range(r)}
        acc = 0
        for p in pts: acc |= 1 << p; fam.add(acc)
        for _ in range(M): fam.add(rng.getrandbits(K))
        ch = True
        while ch:
            ch = False
            for a, b in itertools.combinations(list(fam), 2):
                if a & b not in fam: fam.add(a & b); ch = True
        L = ss.Lat(sorted(fam, key=lambda x: (bin(x).count('1'), x)))
        assert L.height == H
        for i in range(r):
            e = L.idx[(1 << P[i]) | (1 << P[(i + 1) % r])]
            assert L.rank[e] == 2 and sum(1 for j in range(L.n) if L.le[j][e] and L.rank[j] == 1) == 2
        yield L
def linepath(H, M, sd, cnt, r):
    """§34.3z³²³ (worker): `lpath H M SEED CNT r` -- height exactly H on K = H points with a PLANTED path of r lines:
    points p_0..p_r, singletons {p_i} and pairs {p_i, p_(i+1)} (i < r) in the family, a maximal chain adding one point at a
    time, and M random sets; closed under intersections.  Each pair is a height-2 element covering exactly its two
    singletons (asserted), so a path of r height-2 elements linked atom to atom is available (room for r-1 walk edges)."""
    rng = random.Random(sd); K = H
    assert r + 1 <= K
    for _ in range(cnt):
        pts = list(range(K)); rng.shuffle(pts); P = pts[:r + 1]
        fam = {0, (1 << K) - 1} | {1 << p for p in P} | {(1 << P[i]) | (1 << P[i + 1]) for i in range(r)}
        acc = 0
        for p in pts: acc |= 1 << p; fam.add(acc)
        for _ in range(M): fam.add(rng.getrandbits(K))
        ch = True
        while ch:
            ch = False
            for a, b in itertools.combinations(list(fam), 2):
                if a & b not in fam: fam.add(a & b); ch = True
        L = ss.Lat(sorted(fam, key=lambda x: (bin(x).count('1'), x)))
        if L.height != H: continue
        if not all(L.rank[L.idx[(1 << P[i]) | (1 << P[i + 1])]] == 2 and
                   sum(1 for j in range(L.n) if L.le[j][L.idx[(1 << P[i]) | (1 << P[i + 1])]] and L.rank[j] == 1) == 2 for i in range(r)):
            continue
        yield L
def lattices(args):
    if args[0] == 'poly':
        H, M, sd, cnt, r = (int(x) for x in args[1:6]); yield from polygon(H, M, sd, cnt, r); return
    if args[0] == 'lpath':
        H, M, sd, cnt, r = (int(x) for x in args[1:6]); yield from linepath(H, M, sd, cnt, r); return
    if args[0] == 'planted':
        H, M, sd, cnt, k = (int(x) for x in args[1:6]); yield from planted(H, M, sd, cnt, k)
    else: yield from tp.lattices(args)
if __name__ == '__main__':
    for L in lattices(sys.argv[1:]):
        w = max(sum(1 for j in range(L.n) if L.rank[j] == r) for r in range(L.height + 1))
        m3 = max((sum(1 for a in range(L.n) if L.rank[a] == 1 and L.le[a][z]) for z in range(L.n) if L.rank[z] == 2), default=0)
        print(f'n={L.n} H={L.height} max-rank-level={w} max atoms under a height-2 element={m3}')
