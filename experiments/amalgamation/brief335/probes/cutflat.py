# Brief run 34 (SAMPLES ONLY): cut (phi(top) <= w, Tb_w at all rows of Z below w) vs flat cut (Tb_w at the ATOM rows of Z
# below w, and descent form lambda_w(m) not <= m at the height-2 rows of Z below w); reflection of fixed atoms of F_w.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from jtred import base
def kinds(m):
    le, h = m.le, m.h; out = []
    for w in range(m.n):
        if h[w] < 3 or w == m.top or not le[m.phi[m.top]][w]: continue
        tb = lambda x: all(not le[m.L.meet[m.F[x][y]][w]][x] for y in m.hi if le[y][w])
        Zw = [x for x in m.Z if x != m.bot and le[x][w]]
        full = all(tb(x) for x in Zw); atomtb = all(tb(x) for x in Zw if h[x] == 1)
        ys, s = restrict(m, w); pos = {y: i for i, y in enumerate(ys)}
        dpl = all(s.lam(pos[x]) is not None and not s.le[s.lam(pos[x])][pos[x]] for x in Zw if h[x] == 2)
        fs = {ys[q] for q in s.fixset()}
        out.append((w, full, atomtb and dpl, atomtb, fs <= m.fixset(), bool(fs)))
    return out
if __name__ == '__main__':
    cnt = collections.Counter()
    for fn in sys.argv[1:]:
        for i, r in enumerate(json.load(open(fn))):
            m = M(r['sets'], r['F'])
            if not m.W0(): continue
            b = base(m); k = kinds(m)
            tag = 'nonbase' if not b else 'base'
            cnt[tag, 'cut', any(x[1] for x in k), 'flat', any(x[2] for x in k), 'atomTb', any(x[3] for x in k)] += 1
            for x in k:
                if x[2]: cnt['flat cut reflects', x[4], 'Ffix nonempty', x[5]] += 1
                if x[3] and not x[2]: cnt['atomTb-only cut reflects', x[4]] += 1
            if fn.startswith('ks_'): print(fn[:12], i, b, k)
    for c in sorted(cnt, key=str): print(c, cnt[c])
