# Briefer (samples only): fix-free forward-closed colour sets S in stored W0 models (NoFix dropped) and SinkBCert.
import json, sys, collections, itertools
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
ms = json.load(open(sys.argv[1])); cnt = collections.Counter()
for r in ms:
    m = M(r['sets'], r['F'])
    K = {c: {e for e in m.cols if m.le[e][m.lam(c)]} for c in m.cols}
    def clos(X):
        X = set(X); ch = True
        while ch:
            ch = False
            for c in list(X):
                if not K[c] <= X: X |= K[c]; ch = True
        return frozenset(X)
    fx = {q for q in m.cols if m.fixed(q)}
    Ss = {clos({c}) for c in m.cols}
    Ss = [S for S in Ss if not (S & fx)]
    if not Ss: cnt['no fixfree S'] += 1; continue
    cnt['models with fixfree S'] += 1
    for S in Ss:
        kb = [(c, c2) for c in S for c2 in S if c != c2 and c2 in K[c] and not (K[c] & K[c2])]
        is2 = len(S) == 2 and all(m.lam(c) in S for c in S)
        def B(c, c2):
            u = m.desc(c); v = m.desc(c2); return m.L.meet[u[m.lidx(c)-1]][v[m.lidx(c2)-1]]
        ok = any(m.cert1(B(c, c2)) for c, c2 in kb)
        stair = any(m.cert1(m.L.meet[a][b]) for c, c2 in kb for a in m.desc(c)[:m.lidx(c)] for b in m.desc(c2)[:m.lidx(c2)])
        cnt[('2cyc' if is2 else 'S size %d' % len(S)) + (' BCert' if ok else ' noBCert') + (' stairCert' if stair else ' noStair') + (' kb' if kb else ' NOkb')] += 1
        if not is2: print(r['src'][-60:], sorted(S), 'lam', {c: m.lam(c) for c in S}, 'fx', fx, 'kb', kb)
for k, x in sorted(cnt.items()): print(x, k)
