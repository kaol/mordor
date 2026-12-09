# Brief run 34 (SAMPLES ONLY): JT models (join_{x in Z} F(x, top) = top): reflecting reductions and base conditions.
import sys, json, collections, itertools
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from reduce import joint
def base(m):
    le, h = m.le, m.h; C = m.cols(); out = []
    tb = m.desc(m.bot); nz = [t for t in tb if t != m.bot]; N = tb.index(nz[-1]) if nz else 0
    if N == 1: out.append('N1')
    if any(all(le[c][x] for c in C) for x in m.Z): out.append('Bounded')
    if not any(sum(le[c][z] for c in C) >= 2 for z in m.Z): out.append('Thin')
    if len(C) <= 2: out.append('C<=2')
    if not any(h[w] >= 3 for w in range(m.n) if w != m.top): out.append('topOnlyHigh')
    lam = {c: m.lam(c) for c in C}
    if all(any(le[e][lam[c]] and le[e][lam[d]] for e in C) for c, d in itertools.combinations(C, 2)): out.append('hint')
    return out
if __name__ == '__main__':
    pool = json.load(open(sys.argv[1])); cnt = collections.Counter()
    for i, r in enumerate(pool):
        m = M(r['sets'], r['F']); le = m.le; h = m.h; fx = m.fixset(); L = m.L
        if joint(m, m.Z, m.top) != m.top: continue
        b = base(m); refl = []
        for w in range(m.n):
            if h[w] < 3 or w == m.top: continue
            ys, s = restrict(m, w)
            if not s.W0(): continue
            fs = {ys[q] for q in s.fixset()}
            if fs and fs <= fx:
                Zw = [z for z in m.Z if le[z][w]]
                at = all(le[m.F[q][m.top]][w] for q in Zw if h[q] <= 1)
                coat = m.top in L.covers_up[w]
                refl.append((w, 'atomsTop' if at else 'notAtomsTop', 'coat' if coat else 'noncoat', 'fixq<=w' if any(le[q][w] for q in fx) else '-'))
        cnt['JT model: has reflecting', bool(refl), 'base', tuple(b)] += 1
        for t in set(x[1:] for x in refl): cnt['reflect type', t] += 1
        cnt['some atomsTop reflecting', any(x[1] == 'atomsTop' for x in refl)] += 1
    for k in sorted(cnt, key=str): print(k, cnt[k])
