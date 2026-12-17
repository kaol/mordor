"""§34.3z³⁷⁰ samples only: for the given chordless depth-2 cycle in a stored model, list the runs of equal edge meets,
the junction rows J (end row of each run), free edges (em = t), and the polygon-flat columns B (B >= J, h B >= k+1,
F(t,B) <= t), marking whether B is a landing of a cycle row and the length of the run ending at J."""
import json, sys
import tight_probe as tp; ss = tp.ss
fn, C, t = sys.argv[1], json.loads(sys.argv[2]), int(sys.argv[3])
M = json.load(open(fn)); M = M[0] if isinstance(M, list) else M
F = M['F']; k = M['k']; L = ss.Lat(M['sets']); n = L.n; le = L.le; h = L.rank; top = L.top
meet = lambda x, y: max((u for u in range(n) if le[u][x] and le[u][y]), key=lambda u: h[u])
def lam(x):
    u = top
    while h[u] > k + 1: u = F[x][u]
    return u
m = len(C); em = [meet(C[i], C[(i + 1) % m]) for i in range(m)]
lams = {c: lam(c) for c in C}
print('rows', C, 'lams', [lams[c] for c in C], 'em', em, 'free', [i for i in range(m) if em[i] == t])
for i in range(m):
    if em[i] != em[(i + 1) % m]:
        J = C[(i + 1) % m]; j = i; ln = 1
        while em[(j - 1) % m] == em[i] and ln < m: j -= 1; ln += 1
        flats = [(B, h[B], 'line' if B in lams.values() else '', F[t][B]) for B in range(n) if le[J][B] and h[B] >= k + 1 and le[F[t][B]][t]]
        print(' junction', J, 'run value', em[i], 'run length', ln, 'flat cols', flats)
