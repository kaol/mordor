"""Brief run 44, anatomy (no search; brute force on stored models).
For each stored model (sets, F, k): stages R_0..R_{k+1} with provenance (R / a / b-inverse), the exit-up cycles among
height-k rows q < lambda_q (any rows: the NCCr relation), the cycle meet and edge meets, and the HT violators on the
stages: for each j, Viol_j = {x in R_j : exists y, h y >= k+2, F(x,y) <= x}.  Prints the least j with Viol_j nonempty,
the minimal violators, their witness columns y, and the elements b(y) (lfp of F(., y)) with their stage provenance.
Also the identity TK_j <=> every y with b(y) in R_j has h(y) <= k+1 (checked on each model).
  python3 anat44.py FILE.json [FILE2.json ...]"""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss

def analyse(m, tag):
    L = ss.Lat(m['sets']); F = m['F']; k = m['k']; n = L.n; le = L.le; h = L.rank; top = L.top
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{0}]; prov = [{0: 'bot'}]
    for j in range(k + 2):
        D = R[-1]; gen = {}
        for x in D: gen.setdefault(x, 'R')
        for x in D: gen.setdefault(A[x], 'a(%d)' % x)
        for y in range(n):
            if B[y] in D: gen.setdefault(y, 'binv(b=%d)' % B[y])
        newR = {w for w in range(n) if any(le[w][g] for g in gen)}
        R.append(newR); prov.append(gen)
    def desc(g):
        out = [top]
        for _ in range(L.height + 2): out.append(F[g][out[-1]])
        return out
    def lam(q): return next((z for z in desc(q) if h[z] <= k + 1), top)
    on = [q for q in range(n) if h[q] == k and q != top]
    Xr = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
    def edge(c, e): return c != e and le[e][lam(c)] and lam(e) != lam(c)
    Sx = set(Xr)
    while True:
        T = {c for c in Sx if any(edge(c, e) for e in Sx)}
        if T == Sx: break
        Sx = T
    print('==', tag, 'n', n, 'H', L.height, 'k', k, 'width', max(sum(1 for z in range(n) if h[z] == lv) for lv in range(L.height + 1)))
    print('  |R_j| and max height:', [(len(R[j]), max(h[z] for z in R[j]), top in R[j]) for j in range(len(R))])
    print('  cyclic core (rows with out-edge inside, iterated):', sorted(Sx), 'lams', {q: lam(q) for q in sorted(Sx)})
    if Sx:
        mt = top
        for q in Sx: mt = L.meet[mt][q]
        print('  core meet', mt, 'h', h[mt], 'in stages', [j for j in range(len(R)) if mt in R[j]])
        for q in sorted(Sx):
            print('   row', q, 'h', h[q], 'stage', next((j for j in range(len(R)) if q in R[j]), None), 'lam', lam(q), 'h', h[lam(q)],
                  'lam stage', next((j for j in range(len(R)) if lam(q) in R[j]), None), 'a(q)', A[q], 'F(q,lam)', F[q][lam(q)],
                  'out', [e for e in Sx if edge(q, e)])
    high = [y for y in range(n) if h[y] >= k + 2]
    for j in range(len(R)):
        V = sorted(x for x in R[j] if any(le[F[x][y]][x] for y in high))
        tk = not V; tk2 = all(h[y] <= k + 1 for y in range(n) if B[y] in R[j])
        assert tk == tk2, ('TK identity fails', j)
        if V:
            mins = [x for x in V if not any(x2 != x and le[x2][x] for x2 in V)]
            print('  TK_%d fails: %d violators; minimal:' % (j, len(V)), [(x, h[x]) for x in mins])
            ys = sorted({y for y in high if B[y] in R[j]}, key=lambda y: h[y])
            ymin = [y for y in ys if not any(y2 != y and le[y2][y] for y2 in ys)]
            for y in ymin:
                bb = B[y]
                st = next(i for i in range(len(R)) if bb in R[i])
                gens = [(g, prov[st][g]) for g in prov[st] if le[bb][g]]
                print('    minimal high column y', y, 'h', h[y], 'b(y)', bb, 'h', h[bb], 'first stage of b(y)', st,
                      'generators above b(y):', gens[:6])
        else:
            print('  TK_%d holds' % j)
    return L, F, R, A, B, Sx

if __name__ == '__main__':
    for fn in sys.argv[1:]:
        M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
        for i, m in enumerate(Ms): analyse(m, '%s[%d]' % (fn.split('/')[-1], i))
