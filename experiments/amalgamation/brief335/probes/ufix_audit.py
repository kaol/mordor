# Brief run 34 (SAMPLES ONLY): UFix audit on the stored W0 pool.  For every fix-free sink S of the colour digraph K,
# which c in S have a mu-fixed atom below U_c, and how those c differ from the others.  Also global last-high
# localisations (order-minimal / maximal last highs over Z \ {bot}, the bot row's last high).
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief332/probes'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from mdl import M

def sinks(m, C):
    reach = {c: frozenset(m.clos({c})) for c in C}
    return sorted({reach[c] for c in C if all(c in reach[e] for e in reach[c])}, key=sorted)

pool = json.load(open(sys.argv[1])); cnt = collections.Counter(); rows = []
for i, r in enumerate(pool):
    m = M(r['sets'], r['F']); le = m.le; h = m.h; C = m.cols(); fx = m.fixset()
    R = [x for x in m.Z if x != m.bot]
    U = {x: m.U(x) for x in m.Z}
    below = lambda u: any(le[q][u] for q in fx)
    # global localisations
    mins = [x for x in R if not any(le[U[y]][U[x]] and U[y] != U[x] for y in R)]
    maxs = [x for x in R if not any(le[U[x]][U[y]] and U[y] != U[x] for y in R)]
    cnt['Umin_all', all(below(U[x]) for x in mins)] += 1
    cnt['Umin_some', any(below(U[x]) for x in mins)] += 1
    cnt['Umax_all', all(below(U[x]) for x in maxs)] += 1
    cnt['Ubot', below(U[m.bot])] += 1
    for S in sinks(m, C):
        if S & fx: continue
        good = [c for c in S if below(U[c])]
        cnt['sink'] += 1
        cnt['UFix', bool(good)] += 1
        cnt['UFix_every_c', len(good) == len(S)] += 1
        # is the good c an atom lander (lam(c) an atom)?  does U_c lie above lam(c) v q (a Cert1 row)?
        for c in S:
            al = h[m.lam(c)] == 1
            cnt['member atomLander=%s good=%s' % (al, c in good)] += 1
            if c in good:
                q = next(q for q in fx if le[q][U[c]])
                j = m.L.join[m.lam(c)][q]
                cnt['good: lam(c) v q in Z=%s cert1=%s' % (j in m.Zs, j in m.Zs and m.cert1(j))] += 1
                cnt['good: Cert1 row <= U_c', any(m.cert1(z) for z in R if le[z][U[c]])] += 1
        rows.append((i, r['src'][-60:], sorted(S), {c: (m.lam(c), U[c], h[U[c]]) for c in S}, sorted(good), sorted(fx)))
for k in sorted(cnt, key=str): print(k, cnt[k])
for x in rows: print(x)
