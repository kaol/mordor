# Briefer (samples only): B(c,c') = u_{i-1} ^ v_{i'-1} for bad pairs / K-edge bad pairs in stored W0 models (NoFix dropped).
import os, json, sys, hashlib, collections, itertools
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
ROOT = '/home/user/mordor/experiments/amalgamation'
seen = set(); cnt = collections.Counter(); ex = []; w0models = []
for dp, dn, fn in os.walk(ROOT):
    for f in fn:
        if not f.endswith('.json'): continue
        p = os.path.join(dp, f)
        try: d = json.load(open(p))
        except Exception: continue
        for mm in (d if isinstance(d, list) else [d]):
            if not isinstance(mm, dict) or 'sets' not in mm or 'F' not in mm: continue
            k = hashlib.md5(json.dumps([mm['sets'], mm['F']]).encode()).hexdigest()
            if k in seen: continue
            seen.add(k)
            try: m = M(mm['sets'], mm['F'])
            except Exception: continue
            if len(mm['F']) != m.n or not m.W0(): continue
            if not all(m.lam(c) is not None for c in m.cols): continue
            cnt['W0 models'] += 1; w0models.append(dict(src=p, sets=mm['sets'], F=mm['F']))
            K = {c: {e for e in m.cols if m.le[e][m.lam(c)]} for c in m.cols}
            for c, c2 in itertools.combinations(m.cols, 2):
                if K[c] & K[c2]: continue
                kedge = c2 in K[c] or c in K[c2]
                u = m.desc(c); v = m.desc(c2); i = m.lidx(c); i2 = m.lidx(c2)
                B = m.L.meet[u[i-1]][v[i2-1]]
                tag = ('K' if kedge else 'nK') + (' BinZ' if B in m.Zs else ' BnotZ') + (' cert1' if m.cert1(B) else ' notcert1')
                cnt[tag] += 1
                if kedge and not m.cert1(B) and len(ex) < 5: ex.append((p[-50:], c, c2, B, m.h[B], m.lam(B), m.nofix()))
for k, x in sorted(cnt.items()): print(x, k)
for e in ex: print(e)
json.dump(w0models, open(sys.argv[1], 'w'))
