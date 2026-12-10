# brief run 35 (samples only): V4 / V5 / V3 at specific cuts: w = phi(top) (when a candidate cut), every maximal cut.
import sys, collections, json
PD = sys.argv[1]; sys.path.insert(0, PD); sys.argv = sys.argv[:1] + sys.argv[2:]
from cutlib import C, M, load_pool
src = open(PD + '/replay35.py').read().split('for fn in sys.argv[2:]:')[0]
ns = {}; exec(src, ns); ok = ns['ok']
st = collections.Counter(); bad = collections.defaultdict(list)
models = [(x, m) for x, m in load_pool()] + [(x, M(x['sets'], x['F'])) for f in sys.argv[1:] for x in json.load(open(f))]
for idx, (x, m) in enumerate(models):
    s = C(m)
    if not s.cuts or (m.N or 0) < 2 or not m.w0: continue
    st['models'] += 1
    maxc = [w for w in s.cuts if not any(s.le[w][w2] and w2 != w for w2 in s.cuts)]
    for mode in ('V3', 'V4', 'V5'):
        if s.phT in s.cuts:
            st[mode + ' phiTop cut'] += 1; r = not ok(s, m, s.phT, mode); st[mode + ' phiTop good'] += r
            if not r: bad[mode + ' phiTop'].append(idx)
        r = all(not ok(s, m, w, mode) for w in maxc); st[mode + ' all maximal good'] += r
        if not r: bad[mode + ' allmax'].append(idx)
        r = any(not ok(s, m, w, mode) for w in s.cuts); st[mode + ' some'] += r
        if not r: bad[mode + ' some'].append(idx)
print(dict(sorted(st.items()))); print({k: v[:12] for k, v in bad.items()})
