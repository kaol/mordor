# Brief run 34 (SAMPLES ONLY): order-minimal last highs over Z \ {bot}.
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief332/probes'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from mdl import M
pool = json.load(open(sys.argv[1])); cnt = collections.Counter(); ex = []
for i, r in enumerate(pool):
    m = M(r['sets'], r['F']); le = m.le; fx = m.fixset(); R = [x for x in m.Z if x != m.bot]; U = {x: m.U(x) for x in m.Z}
    Us = set(U[x] for x in R); mins = [u for u in Us if not any(le[v][u] and v != u for v in Us)]
    q = min(fx)
    cnt['U_q minimal', U[q] in mins] += 1
    cnt['#min last highs', len(mins)] += 1
    cnt['every min U >= some fixed atom', all(any(le[p][u] for p in fx) for u in mins)] += 1
    # rows whose U is minimal: are they all Cert1 or atom-landers?
    for u in mins:
        xs = [x for x in R if U[x] == u]
        kinds = tuple(sorted(set(('C1' if m.cert1(x) else ('Zl' if m.lam(x) in m.Zs else 'ex')) + str(m.h[m.lam(x)]) for x in xs)))
        cnt['minU rows kinds', kinds, any(le[p][u] for p in fx)] += 1
    # the bot row's last high
    cnt['U_bot minimal', U[m.bot] in mins or not any(le[v][U[m.bot]] and v != U[m.bot] for v in Us)] += 1
    if not all(any(le[p][u] for p in fx) for u in mins) and len(ex) < 5: ex.append((i, r['src'][-50:]))
for k in sorted(cnt, key=str): print(k, cnt[k])
print(ex)
