# Brief run 34 (SAMPLES ONLY): which phi-cuts w (high, < top, phi(top) <= w, Tb_w at rows of Z ^ w) exist.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M, joint
from reflmut import tbw
from jtred import base
pool = json.load(open(sys.argv[1])); cnt = collections.Counter()
for i, r in enumerate(pool):
    m = M(r['sets'], r['F']); le = m.le; h = m.h; L = m.L; t1 = m.phi[m.top]
    cuts = []
    for w in range(m.n):
        if h[w] < 3 or w == m.top or not le[t1][w]: continue
        ys, s = restrict(m, w)
        if tbw(s): cuts.append(w)
    coat = [w for w in cuts if m.top in L.covers_up[w]]
    b = bool(base(m))
    cnt['base' if b else 'open', 'cut exists', bool(cuts), 't1 is a cut', t1 in cuts, 'coatom cut', bool(coat)] += 1
    if cuts and not b:
        allc = [w for w in range(m.n) if h[w] >= 3 and w != m.top and le[t1][w]]
        cnt['open: fraction of candidate w that are cuts', round(len(cuts) / len(allc), 1)] += 1
for k in sorted(cnt, key=str): print(k, cnt[k])
