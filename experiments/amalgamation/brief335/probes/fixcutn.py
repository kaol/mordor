# Brief run 34 (SAMPLES ONLY): FixCutN = some candidate w (high, < top, phi(top) <= w) such that every atom row of Z below
# w violating Tb_w is mu-fixed in F, and every line m of Z below w has lambda_w(m) not <= m (D_p in F_w), except lines
# above a mu-fixed atom (variant FixCutN').  Also: does F_w reflect (fixed atoms of F_w are fixed in F)?
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from jtred import base
from fixcut import viol, w0n
cnt = collections.Counter()
for fn in sys.argv[1:]:
    for i, r in enumerate(json.load(open(fn))):
        m = M(r['sets'], r['F']); h = m.h; le = m.le
        if not (m.mono() and w0n(m)): continue
        fx = m.fixset(); tag = 'nonbase' if not base(m) else 'base'
        ok = ok2 = False; refl = True
        for w in range(m.n):
            if h[w] < 3 or w == m.top or not le[m.phi[m.top]][w]: continue
            if not all(x in fx for x in viol(m, w) if h[x] == 1): continue
            ys, s = restrict(m, w); pos = {y: k for k, y in enumerate(ys)}
            badl = [x for x in m.Z if h[x] == 2 and le[x][w] and (s.lam(pos[x]) is None or s.le[s.lam(pos[x])][pos[x]])]
            if not badl: ok = True; refl &= {ys[q] for q in s.fixset()} <= fx
            if all(any(le[q][x] for q in fx) for x in badl): ok2 = True
        cnt[tag, 'W0' if m.W0() else 'W0N', 'FixCutN', ok, "FixCutN'", ok2] += 1
        if ok: cnt['FixCutN restrictions reflect', refl] += 1
        if fn.startswith('ks_'): print(fn[:10], i, tag, ok, ok2)
for k in sorted(cnt, key=str): print(k, cnt[k])
