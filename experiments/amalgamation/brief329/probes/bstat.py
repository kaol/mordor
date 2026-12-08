# Briefer (samples only): the last-high meet B = u_{i-1} ^ v_{i'-1} of a 2-cycle (phi(B) <= d ^ c = bot, so B in Z).
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
ms = json.load(open(sys.argv[1])); world = sys.argv[2]
cnt = collections.Counter(); ex = []
for r in ms:
    m = M(r['sets'], r['F'])
    if not m.base(): continue
    if world == 'W': ok = m.Wb() and m.nofix()
    elif world == 'Wx': ok = m.Wb() and not m.nofix()
    elif world == 'W0': ok = m.W0()
    elif world == 'all': ok = True
    if not ok: continue
    fx = [q for q in m.Zs if m.fixed(q)]
    viol = [z for z in m.PJ if m.lam(z) is not None and m.le[m.lam(z)][z]]
    for c, d in m.cyc2():
        cnt['cyc'] += 1
        u = m.desc(c); v = m.desc(d); i = m.lidx(c); i2 = m.lidx(d)
        B = m.L.meet[u[i-1]][v[i2-1]]; J = m.L.join[c][d]
        assert m.phi[B] == m.bot
        at = [a for a in m.atoms if m.le[a][B]]; co = [a for a in m.cols if m.le[a][B]]
        lb = m.lam(B)
        key = 'h%d' % m.h[B] + (' c' if m.le[c][B] else '') + (' d' if m.le[d][B] else '') + ' nat%d ncol%d' % (len(at), len(co))
        cnt[key] += 1
        cnt['B=J' if B == J else 'B!=J'] += 1
        third = [s for s in co if s not in (c, d)]
        if lb is not None:
            cnt['lamB inZ' if lb in m.Zs else 'lamB exit'] += 1
            if lb not in m.Zs: cnt['B cert1' if m.le[m.phi[lb]][B] else 'B exit non-cert1'] += 1
            if lb in m.Zs: cnt['lamB<=B' if m.le[lb][B] else 'lamB not<=B'] += 1
        cnt['third fixed' if any(s in fx for s in third) else 'no third fixed'] += 1
        cnt['B viol' if B in viol else 'B not viol'] += 1
        if len(ex) < 12: ex.append((r['src'].split('amalgamation/')[1][-50:], c, d, 'B', B, m.h[B], at, co, 'lamB', lb, 'J', J, 'viol', viol, 'fx', fx))
for k in sorted(cnt, key=str): print(k, cnt[k])
for e in ex: print(e)
