# Brief run 34 (SAMPLES ONLY): at the cut candidates w (high, < top, phi(top) <= w), which rows of Z below w violate Tb_w
# (F(x, y) meet w <= x for a high y <= w)?  FixCut: some candidate w whose atom-row violators are all mu-fixed atoms;
# FixCutFull: same with all violators (atoms and lines) mu-fixed atoms / or lines with D_p in F_w.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from jtred import base
def viol(m, w):
    le = m.le
    return sorted({x for x in m.Z if x != m.bot and le[x][w] for y in m.hi if le[y][w] and le[m.L.meet[m.F[x][y]][w]][x]})
def w0n(m):
    le, h = m.le, m.h
    return (all(m.lam(x) is not None for x in m.Z) and all(not le[m.F[x][y]][x] for x in m.Z if h[x] == 1 for y in m.hi)
            and all(not le[m.lam(x)][x] for x in m.Z if h[x] == 2))
if __name__ == "__main__":
    cnt = collections.Counter()
    for fn in sys.argv[1:]:
        for i, r in enumerate(json.load(open(fn))):
            m = M(r['sets'], r['F']); h = m.h
            if not (m.mono() and w0n(m)): continue
            fx = m.fixset(); b = base(m); tag = 'nonbase' if not b else 'base'
            cands = [w for w in range(m.n) if h[w] >= 3 and w != m.top and m.le[m.phi[m.top]][w]]
            V = {w: viol(m, w) for w in cands}
            atomOK = [w for w in cands if all(x in fx for x in V[w] if h[x] == 1)]
            cnt[tag, 'W0' if m.W0() else 'W0N-only', 'FixCut(atoms)', bool(atomOK)] += 1
            for w in cands:
                for x in V[w]:
                    cnt['violator', 'atom' if h[x] == 1 else 'line', 'fixed' if x in fx else ('colour' if x in m.cols() else 'other')] += 1
            if fn.startswith('ks_'): print(fn[:10], i, 'fix', fx, {w: V[w] for w in cands})
    for k in sorted(cnt, key=str): print(k, cnt[k])
