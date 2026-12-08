# Briefer: bank replay (no search) of BC (lead), STC (programme B), R1-tau (programme C) on every model in the repo bank
# that lies in W0 with NoFix dropped (CG not required).  Definitional (mod.py); monotonicity rechecked.
import sys, json, os, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
cnt = collections.Counter()
for f in sorted('/home/user/mordor/experiments/amalgamation/bank/' + x for x in os.listdir('/home/user/mordor/experiments/amalgamation/bank') if x.endswith('.json')):
    if f.endswith('index.json'): continue
    try: D = json.load(open(f))
    except Exception: continue
    Ms = D if isinstance(D, list) else [D]
    for r in Ms:
        if not isinstance(r, dict) or 'sets' not in r or 'F' not in r: continue
        F = json.loads(r['F']) if isinstance(r['F'], str) else r['F']
        try: s = M(r['sets'], F)
        except Exception: cnt['unparsed'] += 1; continue
        if len(F) != s.n or not s.W0(): cnt['not W0'] += 1; continue
        if not s.monotone(): cnt['W0 not monotone'] += 1; continue
        cnt['W0 models'] += 1
        cy = s.cyc2()
        for c, d in cy:
            B = s.L.meet[s.desc(c)[s.lidx(c)-1]][s.desc(d)[s.lidx(d)-1]]; J = s.L.join[c][d]
            reg = 'R1' if s.le[J][B] else 'R2'
            cnt['2-cycles %s' % reg] += 1
            if not s.cert1(B): cnt['BC FAIL'] += 1; print('BC FAIL', f, c, d)
            if not s.cert1(J): cnt['TCJ2 fail (mutant) %s' % reg] += 1
            if reg == 'R1':
                taus = [t for t in s.atoms if s.le[t][J] and t not in (c, d)]
                if not any(s.fixed(t) and s.lam(t) == s.lam(J) for t in taus): cnt['R1-tau FAIL'] += 1; print('R1tau FAIL', f, c, d)
        K = {c: {e for e in s.cols if s.le[e][s.lam(c)]} for c in s.cols}
        def clos(X):
            X = set(X)
            while True:
                Y = X.union(*[K[c] for c in X])
                if Y == X: return frozenset(X)
                X = Y
        fx = {q for q in s.cols if s.fixed(q)}; on2 = {x for p in cy for x in p}
        for S in {clos({c}) for c in s.cols}:
            if S & fx: continue
            cnt['fix-free closed S'] += 1
            if not (S & on2): cnt['STC FAIL'] += 1; print('STC FAIL', f, sorted(S))
            if S - on2: cnt['STCm fail (mutant)'] += 1
for k, x in sorted(cnt.items()): print(x, k)
