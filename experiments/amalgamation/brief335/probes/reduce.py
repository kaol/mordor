# Brief run 34 (SAMPLES ONLY): minimal-counterexample reductions.  For a W0 model (L, F) and a high w < top, the
# restriction F_w(x, y) = F(x, y) meet w on the down-set (sublattice) of w.  Reduce(w): F_w is monotone and W0 (n1
# included), and every mu-fixed atom of F_w is mu-fixed in F (fixed atoms reflect).  Under NoFix(F) a reflecting W0
# restriction is a SMALLER W0 model without a fixed atom, so "every W0 model above a base has a reflecting reduction"
# + the base gives CertAtom by induction on |L|.
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief332/probes'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from mdl import M

def restrict(m, w):
    ys = sorted([y for y in range(m.n) if m.le[y][w]], key=lambda y: (bin(m.L.S[y]).count('1'), m.L.S[y]))
    pos = {y: i for i, y in enumerate(ys)}
    sets = [m.L.S[y] for y in ys]
    F = [[pos[m.L.meet[m.F[x][y]][w]] for y in ys] for x in ys]
    return ys, M(sets, F)

def joint(m, rows, y):
    v = m.bot
    for x in rows: v = m.L.join[v][m.F[x][y]]
    return v
def gfp(m, rows):
    y = m.top; seq = [y]
    while True:
        z = joint(m, rows, y)
        if z == y: return y, seq
        y = z; seq.append(y)
def reductions(m):
    out = []
    fx = m.fixset()
    for w in range(m.n):
        if m.h[w] < 3 or w == m.top: continue
        ys, s = restrict(m, w)
        if not s.W0(): out.append((w, 'notW0')); continue
        fs = {ys[q] for q in s.fixset()}
        out.append((w, 'reflect' if fs <= fx and fs else ('nofix' if not fs else 'newfix')))
    return out

if __name__ == '__main__':
    pool = json.load(open(sys.argv[1])); cnt = collections.Counter(); ex = []
    for i, r in enumerate(pool):
        m = M(r['sets'], r['F']); red = reductions(m)
        kinds = collections.Counter(k for _, k in red)
        has = kinds['reflect'] > 0
        cnt['has reflecting reduction', has] += 1
        cnt['has W0 reduction', kinds['reflect'] + kinds['newfix'] + kinds['nofix'] > 0] += 1
        cnt['some W0 reduction with NO fixed atom (CertAtom cex at smaller size!)', kinds['nofix'] > 0] += 1
        cnt['some W0 reduction with a NEW fixed atom', kinds['newfix'] > 0] += 1
        # coatom reductions only
        if not has and len(ex) < 8: ex.append((i, r['src'][-50:], m.n, dict(kinds)))
    for k in sorted(cnt, key=str): print(k, cnt[k])
    print(ex)
