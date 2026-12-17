"""§34.3z³⁷¹ samples only: for each banked depth-2 M3 model, at each triple x of the cycle (rows a, b, c with
x = a ⊓ b = b ⊓ c), list the HT witnesses y (h y >= k+2, y >= x, F(x,y) <= x), and mark y = λ_a ⊔ λ_b, descent points
of a, b, c, and ⊤; also F(x, λ_a ⊔ λ_b) and F(x, d) for the last high descent point d of b."""
import json, sys
import tight_probe as tp; ss = tp.ss
for fn, C, t in [('s370_m3_triple_k2_c10', [7, 8, 11, 12, 10], 0), ('s370_m3_triple_k2_c12_m35', [9, 14, 18, 16, 15], 0),
                 ('s370_m3_triple_k2_c12_m36', [7, 8, 13, 18, 17, 15], 0), ('s370_m3_triple_k3_h6', [26, 33, 34, 29, 27], 4),
                 ('s370_m3_triple_k3_h7', [30, 31, 40, 41, 39], 6)]:
    M = json.load(open('bank/' + fn + '.json')); F = M['F']; k = M['k']; L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top
    jn, mt = L.join, L.meet
    def desc(x):
        u = top; ds = [u]
        while h[u] > k + 1: u = F[x][u]; ds.append(u)
        return ds
    lam = lambda x: desc(x)[-1]
    m = len(C)
    for i in range(m):
        a, b, c = C[i], C[(i + 1) % m], C[(i + 2) % m]
        x = mt[a][b]
        if x != mt[b][c]: continue
        Y = [y for y in range(n) if h[y] >= k + 2 and le[x][y] and le[F[x][y]][x]]
        J = jn[lam(a)][lam(b)]
        tag = lambda y: ('J' if y == J else '') + ('Da' if y in desc(a) else '') + ('Db' if y in desc(b) else '') + ('Dc' if y in desc(c) else '') + ('T' if y == top else '')
        print(fn, 'triple', x, 'rows', (a, b, c), 'lams', (lam(a), lam(b), lam(c)), 'J=λa⊔λb', J, 'h', h[J], 'F(x,J)', F[x][J],
              'desc b', desc(b), 'F(x,desc b)', [F[x][d] for d in desc(b)], '| witnesses', [(y, h[y], tag(y)) for y in Y][:8])
