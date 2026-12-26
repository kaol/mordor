"""brief395 vrf397.py: brute-force check of brief run 56's statements on a stored model (sets, F, k, S), written from
brief395/brief.md §3 on lat395.py (independent of the SAT testers and of separator_stages / lat393).
argv: model.json [S as comma list, overrides the stored S]
For the S given: world clauses of W_PC (min1, change-free, <= 3 edge atoms, J != top, carried region HT), then per edge
atom t: J F_t-prefixed, F(t,J), FJ cap, head outputs at J (HeadGap), Q_t, QJ, and which carried edges are pinned
(own / prev = target above t / next = atom below both ends of an edge leaving a row above t).
Prints, per candidate, the atoms at which its hypothesis holds and its conclusion fails."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief395/probes')
from lat395 import World, load

def capy(L, k, x):
    return any(L.h[y] <= k + 1 and L.le[x][y] for y in range(L.n))

def check(m, S=None):
    W = World(m); L = W.L; F = W.F; k = W.k; h = L.h; le = L.le; top = L.top
    I = W.analyse(S)
    S = I['S']; lam = I['lam']; Jv = I['J']; Pi = I['Pi']; u = W.u
    E = I['E']; eat = I['eat']
    carried = [ed for ed in I['edges'] if ed['carried']]
    heads = [ed for ed in I['edges'] if not ed['carried']]
    pinned = [ed for ed in carried if ed['pins']]
    world = dict(min1=I['min1'], change_free=not I['change'], atoms_le3=len(eat) <= 3, J_ne_top=Jv != top,
                 carried_clean=not pinned)
    print(f"  S {S} lines {[lam[c] for c in S]} J {Jv} (h {h[Jv]}) top {top} u {u} Pi {Pi} (h {h[Pi]}) edge atoms {eat}")
    print(f"  W_PC clauses {world}")
    print(f"  carried {[(e['c'], e['e'], e['t']) for e in carried]} pinned {[(e['c'], e['e'], e['t'], e['pins']) for e in pinned]}")
    print(f"  heads {[(e['c'], e['e'], e['t'], e['pins']) for e in heads]}")
    def prv(t):   # atoms t0 != t of a carried edge whose target lies above t
        return {e['t'] for e in carried if e['t'] != t and le[t][e['e']]}
    def nxt(t):   # atoms t0 != t below both ends of an S-edge whose source lies above t
        return {t0 for (c, e) in E if le[t][c] for t0 in eat if t0 != t and le[t0][c] and le[t0][e]}
    def clean(atoms):
        return not any(e['t'] in atoms for e in pinned)
    def outJ(atoms):
        return all(le[e['e']][L.join[F[e['t']][Jv]][e['t']]] for e in carried
                   if e['t'] in atoms and le[F[e['t']][Jv]][Jv])
    base = world['min1'] and world['change_free'] and world['atoms_le3']
    res = {}
    for t in eat:
        pref = le[F[t][Jv]][Jv]
        fj = capy(L, k, L.J(F[t][Jv], t, Pi))
        hg_fail = [(e['c'], e['e']) for e in heads if e['t'] == t and le[e['e']][L.join[F[t][Jv]][t]]]
        Jt = L.J(*[lam[q] for q in S if le[t][q]]); Q = W.lpb(t, Jt)
        others = set(eat) - {t}
        print(f"  atom {t}: J pref {pref} F(t,J) {F[t][Jv]} (h {h[F[t][Jv]]}) FJcap {fj} head outputs at J hold at {hg_fail}"
              f" Q_t {Q} QJ {Q in (Jv, top)} prev {sorted(prv(t))} next {sorted(nxt(t))}"
              f" clean: own {clean({t})} prev {clean(prv(t))} next {clean(nxt(t))} others {clean(others)}")
        hyp = {'FJ': clean(set(eat)), 'FJloc': clean({t}), 'FJoth': clean(others), 'FJprv': clean({t} | prv(t)),
               'FJnxt': clean({t} | nxt(t)), 'FJoutJ': outJ(set(eat)), 'FJoutJloc': outJ({t})}
        for nm, hy in hyp.items():
            if base and world['J_ne_top'] and hy and pref and not fj: res.setdefault(nm, []).append(t)
        hhyp = {'HG': clean(set(eat)), 'HGloc': clean({t}), 'HGoth': clean(others), 'HGprv': clean({t} | prv(t)),
                'HGnxt': clean({t} | nxt(t))}
        for nm, hy in hhyp.items():
            if base and world['J_ne_top'] and hy and pref and hg_fail: res.setdefault(nm, []).append(t)
        if base and world['J_ne_top'] and clean({t}) and Q not in (Jv, top): res.setdefault('QJloc', []).append(t)
        if base and not world['J_ne_top'] and clean(set(eat)) and pref and not fj: res.setdefault('FJ_noJ', []).append(t)
        if base and not world['J_ne_top'] and clean(set(eat)) and pref and hg_fail: res.setdefault('HG_noJ', []).append(t)
    print(f"  FAILURES (candidate: atoms where hypothesis holds and conclusion fails): {res}")
    return res

if __name__ == '__main__':
    Sarg = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else None
    for m in load(sys.argv[1]):
        if Sarg is None and m.get('S') is None: continue
        print('==', sys.argv[1].split('/')[-1], m.get('idx', ''), m.get('col', ''))
        check(m, Sarg)
