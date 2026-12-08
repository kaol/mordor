# Briefer (samples only): global objects of a 2-cycle in stored models.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
ms = json.load(open(sys.argv[1])); world = sys.argv[2]
def lpp(m, A):   # least prefixed point of phi above A
    cand = [t for t in range(m.n) if m.le[A][t] and m.le[m.phi[t]][t]]
    T = m.top
    for t in cand: T = m.L.meet[T][t]
    return T
cnt = collections.Counter(); ex = []
for r in ms:
    m = M(r['sets'], r['F'])
    if not m.base(): continue
    if world == 'Wp':   # W+ and NoFix: W base + every Z row lands + Tb at non-PJ rows of Z + CG at non-PJ rows of Z
        ok = m.Wb() and m.nofix() and all(m.lam(x) is not None for x in m.Zs) and all(m.tb(x) for x in m.Zs if x != m.bot and x not in m.PJ) and all(m.cg(x) for x in m.Zs if x not in m.PJ)
    elif world == 'W': ok = m.Wb() and m.nofix()
    elif world == 'Wx': ok = m.Wb() and not m.nofix()
    elif world == 'W0': ok = m.W0()
    if not ok: continue
    viol = [z for z in m.PJ if m.lam(z) is not None and m.le[m.lam(z)][z]]
    fx = [q for q in m.Zs if m.fixed(q)]
    for c, d in m.cyc2():
        cnt['cyc'] += 1
        J = m.L.join[c][d]; T = lpp(m, J)
        fr = m.frontier(c, d); frz = [z for _, _, z in fr]
        frPJ = [z for z in frz if z in m.PJ]
        Tall = m.bot
        for z in frz: Tall = m.L.join[Tall][z]
        T2 = lpp(m, Tall)
        cnt['hJ=%d' % m.h[J]] += 1; cnt['JinZ' if J in m.Zs else 'JnotZ'] += 1
        cnt['hT=%d' % m.h[T]] += 1; cnt['TinZ' if T in m.Zs else 'TnotZ'] += 1
        cnt['T==J' if T == J else 'T!=J'] += 1
        cnt['nfrPJ=%d' % len(set(frPJ))] += 1
        cnt['violbelowT' if any(m.le[v][T] for v in viol) else 'noviolbelowT'] += 1
        cnt['violbelowT2' if any(m.le[v][T2] for v in viol) else 'noviolbelowT2'] += 1
        cnt['fixbelowT2' if any(m.le[q][T2] for q in fx) else 'nofixbelowT2'] += 1
        cnt['violOnFr' if any(v in frz for v in viol) else 'violOffFr'] += 1
        third = [s for s in m.cols if s not in (c, d) and any(m.le[s][z] for z in frz)]
        cnt['third' if third else 'nothird'] += 1
        if len(ex) < 6: ex.append((r['src'].split('amalgamation/')[1], c, d, J, m.h[J], T, m.h[T], frz, viol, fx, third))
for k in sorted(cnt, key=str): print(k, cnt[k])
for e in ex: print(e)
