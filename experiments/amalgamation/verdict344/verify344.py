# §34.3z³⁴⁴: brute-force definitional re-check of brief run 37's counterexamples (own code; a, b by Kleene iteration).
import sys, json
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import separator_stages as ss
def analyse(M, K=6):
    L = ss.Lat(M['sets']); F = M['F']; n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for y in range(n):
            for x2 in range(n):
                if le[x][x2]: assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'not monotone'
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{0}]
    for _ in range(K):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    def desc(g):
        out = [top]
        for _ in range(L.height + 1): out.append(F[g][out[-1]])
        return out
    good = lambda g: le[g][A[g]] or g in desc(g)
    tight = lambda i: all(h[z] <= i for z in R[i])
    return L, F, R, good, tight, h, top
def backgood_fails(M, j, m):
    L, F, R, good, tight, h, top = analyse(M)
    hyp = top not in R[j + m] and tight(j + m)
    return hyp and not any(good(g) for g in R[j] if g != top and h[g] >= j)
def diagtopk_fails(M, k):    # residue level k: no on-time-or-ahead diagonal element of R_k
    L, F, R, good, tight, h, top = analyse(M)
    le = L.le
    res = top not in R[k + 1] and tight(k + 1) and not tight(k) and not any(
        h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in R[i])
    return res and not any(h[r] >= k and r != top and le[r][F[r][r]] for r in R[k])
if __name__ == '__main__':
    d = sys.argv[1]
    for fn, test in [('b37_backgood12_closure6_h6.json', lambda M: backgood_fails(M, 1, 2)),
                     ('b37_backgood22_tall9_h9.json', lambda M: backgood_fails(M, 2, 2)),
                     ('b37_diagtopk_tall8_h8.json', lambda M: diagtopk_fails(M, 2))]:
        M = json.load(open(f'{d}/{fn}')); M = M[0] if isinstance(M, list) else M
        L, F, R, good, tight, h, top = analyse(M)
        print(fn, 'n', L.n, 'H', L.height, 'pattern', ''.join('T' if tight(i) else 'n' for i in range(5)), 'FAILS' if test(M) else 'does NOT fail')
