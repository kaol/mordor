"""brief run 31 (samples only): for each W0 model with NoFix failing, every fixed-free forward-closed colour set S
(closures of single colours and sinks) -- does some K-edge bad pair inside S have
  FF: a mu-fixed atom below one of its frontier elements, FL: a mu-fixed frontier link, FC: a Cert1 frontier corner?
Also checks the Lean-provable LocalKHint (fixFree_closed_kbad): S contains a K-edge bad pair."""
import sys, os, itertools, collections; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kan import analyse, load; from frfix import frontier; import bank
def closure(A, c):
    S = {c}; st = [c]
    while st:
        x = st.pop()
        for y in A['K'][x]:
            if y not in S: S.add(y); st.append(y)
    return frozenset(S)
tot = collections.Counter(); seen = set()
for p in sys.argv[1:]:
    for k, m in enumerate(load(p)):
        if not isinstance(m, dict) or 'sets' not in m: continue
        key = str(m['sets']) + str(m['F'])
        if key in seen: continue
        seen.add(key)
        A = analyse(m['sets'], m['F'])
        if A['nofix'] or not bank.M(m['sets'], m['F']).w0: continue
        le, lam, Z, phi = A['le'], A['lam'], A['Z'], A['phi']; fixed = set(A['fixed'])
        if any(lam[c] is None for c in A['cols']): continue
        Ss = {closure(A, c) for c in A['cols']}
        Ss = {S for S in Ss if not (S & fixed)}
        tot['models'] += 1
        for S in Ss:
            kb = [P for P in A['badk'] if set(P) <= S]
            tot['fixfree closed S'] += 1
            if not kb: tot['LocalKHint FAIL'] += 1; print('LocalKHint FAIL', p, k, sorted(S)); continue
            res = {'FF': False, 'FL': False, 'FC': False}
            for c, d in kb:
                fr, links = frontier(A, c, d)
                res['FF'] |= any(le[q][z] for q in fixed for z in fr)
                res['FL'] |= bool(fixed & links)
                res['FC'] |= any(z in Z and z != A['bot'] and lam[z] is not None and lam[z] not in Z and le[phi[lam[z]]][z] for z in fr)
            for key2, v in res.items():
                if not v: tot[key2 + ' fail'] += 1
            if not all(res.values()): print(os.path.basename(p), k, 'S', sorted(S), 'fixed', sorted(fixed), 'kb', kb, res, 'lam', {c: lam[c] for c in A['cols']})
print(dict(tot))
