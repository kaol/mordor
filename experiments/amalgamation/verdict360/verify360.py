"""§34.3z³⁶⁰ verdict: own brute-force check of brief run 43's counterexamples (written from the statements, not from
the brief's replay). For a model {sets, F, k} and a claimed cycle: F monotone in both arguments; landing λ_q = first
element of height <= k+1 on row q's descent from top; X = height-k rows q with q < λ_q and h λ_q = k+1; edge c -> e iff
e <= λ_c and λ_e != λ_c; the claimed cycle is a chordless cycle of that digraph; report where HT fails."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import tight_probe as tp; ss = tp.ss
for fn in sys.argv[1:]:
    M = json.load(open(fn)); L = ss.Lat(M['sets']); F = M['F']; k = M['k']; n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    def lam(q):
        u = top; seen = set()
        while h[u] > k + 1:
            if u in seen: return None
            seen.add(u); u = F[q][u]
        return u
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and h[lam(q)] == k + 1 and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
    cy = M['cycle']; m = len(cy)
    assert all(c in X for c in cy), 'rows'
    assert [lam(c) for c in cy] == M['lines'], ('lines', [lam(c) for c in cy])
    assert all(cy[(i + 1) % m] in E[cy[i]] for i in range(m)), 'edges'
    chords = [(cy[i], cy[j]) for i in range(m) for j in range(m) if j != (i + 1) % m and cy[j] in E[cy[i]]]
    s = cy[0]
    for q in cy: s = L.meet[s][q]
    ht = lambda t: all(not le[F[t][B]][t] for B in range(n) if h[B] >= k + 2)
    below = [t for t in range(n) if any(le[t][q] for q in cy)]
    em = [L.meet[cy[i]][cy[(i + 1) % m]] for i in range(m)]
    print(fn.split('/')[-1], 'n', n, 'H', L.height, 'k', k, 'cycle', cy, 'chords', chords, 'meet', s, 'h', h[s],
          'HT fails below rows at', [t for t in below if not ht(t)], 'HT fails at h<=k anywhere', [t for t in range(n) if h[t] <= k and not ht(t)],
          'edge meets', em, 'HT at meet', ht(s), 'HT at edge meets', all(ht(t) for t in em), '|X|', len(X))
