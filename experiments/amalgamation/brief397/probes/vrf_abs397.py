"""brief397 vrf_abs397.py: independent replay of an abstract model dumped by abs397.py (or a corpus model).

1. Rebuilds the lattice from the dumped order `le`, checks it is a lattice (every pair has a least upper bound and a
   greatest lower bound), and represents element x by the bit set of its down-set, so brief395's independent lattice
   code (lat395.World: subset order, longest-chain heights, landings by descent, edges, carried/head, regions, Q_t)
   can be reused unchanged.
2. Extends F from the first arguments X to every x by F(x,y) = join{F(x',y) : x' in X, x' <= x} (bottom if none) and
   checks that F is monotone in both arguments (lat395 asserts it again).
3. With S = the six rows, recomputes everything from the definitions of brief397/brief.md (no role names from the
   solver are used): rows, landings, S-edges, min1, change-free, edge atoms, J, J != top, carried/head edges, next atom
   (atom of the run that leaves t's exit junction), then per edge atom t:
     WinOutQ inputs: outputs at every F_t-prefixed T >= lam_c v lam_e on t's carried edges (e <= F(t,T) v t),
                     the next atom's output at J on its carried edges (when J is F_t'-prefixed);
     conclusion HeadGapQ: Q_t != top => e not<= F(t,Q_t) v t on t's head edges.
   Prints the failures of WinOutQ and of the variants (HeadGap form, region HT forms).
usage: vrf_abs397.py model.json [model.json ...]
"""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief395/probes')
from lat395 import World


def to_corpus_model(d):
    n = len(d['le']); le = d['le']
    for x in range(n):
        for y in range(n):
            ubs = [z for z in range(n) if le[x][z] and le[y][z]]
            lub = [z for z in ubs if all(le[z][w] for w in ubs)]
            lbs = [z for z in range(n) if le[z][x] and le[z][y]]
            glb = [z for z in lbs if all(le[w][z] for w in lbs)]
            assert len(lub) == 1 and len(glb) == 1, ('not a lattice', x, y)
    for x in range(n):
        for y in range(n):
            if x != y: assert not (le[x][y] and le[y][x]), 'not antisymmetric'
            for z in range(n): assert not (le[x][y] and le[y][z]) or le[x][z], 'not transitive'
    sets = [sum(1 << y for y in range(n) if le[y][x]) for x in range(n)]
    X = d['X']; Fx = d['F']

    def join(xs):
        r = [z for z in range(n) if all(le[x][z] for x in xs)]
        return [z for z in r if all(le[z][w] for w in r)][0]
    F = [[join([Fx[i][y] for i, xp in enumerate(X) if le[xp][x]]) for y in range(n)] for x in range(n)]
    for i, xp in enumerate(X):
        assert F[xp] == Fx[i], ('extension changed F on X', xp)
    return dict(sets=sets, F=F, k=2, S=[5, 6, 7, 8, 9, 10]), join


def check(m, join, label=''):
    W = World(m); L = W.L; F = W.F; k = W.k; h = L.h; le = L.le; top = L.top; n = L.n
    I = W.analyse(m['S'])
    S = I['S']; lam = I['lam']; Jv = I['J']; Pi = I['Pi']; E = I['E']; eat = I['eat']
    carried = [ed for ed in I['edges'] if ed['carried']]
    heads = [ed for ed in I['edges'] if not ed['carried']]
    world = dict(min1=I['min1'], change_free=not I['change'], atoms_le3=len(eat) <= 3, J_ne_top=Jv != top)
    print(f"== {label} n={n} H={h[top]} S={S} lines={[lam[c] for c in S]} edges={E} J={Jv}(h{h[Jv]}) top={top} "
          f"u={W.u} edge atoms={eat} Pi={Pi}(h{h[Pi]})")
    print(f"   frame: {world}")
    print(f"   carried={[(e['c'], e['e'], e['t'], 'pins' if e['pins'] else 'clean') for e in carried]} "
          f"heads={[(e['c'], e['e'], e['t'], 'pins' if e['pins'] else 'clean') for e in heads]}")

    def nxt(t):
        return {t0 for (c, e) in E if le[t][c] for t0 in eat if t0 != t and le[t0][c] and le[t0][e]}

    def pref(t, T): return le[F[t][T]][T]

    def out_at(ed, T): return le[ed['e']][L.join[F[ed['t']][T]][ed['t']]]

    def outs_all(ed):
        lo = L.join[lam[ed['c']]][lam[ed['e']]]
        return all(out_at(ed, T) for T in range(n) if le[lo][T] and pref(ed['t'], T))

    def out_J(ed): return (not pref(ed['t'], Jv)) or out_at(ed, Jv)
    frame = all(world.values())
    fails = {}
    for t in eat:
        mine = [ed for ed in carried if ed['t'] == t]
        nx = nxt(t)
        theirs = [ed for ed in carried if ed['t'] in nx]
        Jt = L.J(*[lam[q] for q in S if le[t][q]]); Q = W.lpb(t, Jt)
        hgq_fail = Q != top and any(le[ed['e']][L.join[F[t][Q]][t]] for ed in heads if ed['t'] == t)
        hg_fail = pref(t, Jv) and any(le[ed['e']][L.join[F[t][Jv]][t]] for ed in heads if ed['t'] == t)
        xo = all(outs_all(ed) for ed in mine); yj = all(out_J(ed) for ed in theirs); yo = all(outs_all(ed) for ed in theirs)
        nxtQ = all(out_at(ed, Q) for ed in theirs)        # next atom's carried output AT Q_t (unconditional)
        farrow = [all(le[q][Q] for q in S)]                # every S-row below Q_t (i.e. Q_t >= J)
        if Q != top and nxtQ: assert not hgq_fail, 'exit-capture lemma violated (headGap_of_nextOut)'
        xclean = all(not ed['pins'] for ed in mine); yclean = all(not ed['pins'] for ed in theirs)
        print(f"   atom {t}: next {sorted(nx)} J_t {Jt} Q_t {Q}(h{h[Q]}) QJ {Q in (Jv, top)} F(t,Q) {F[t][Q]} "
              f"F(t,J) {F[t][Jv]} Jpref_t {pref(t, Jv)} Jpref_next {[pref(t0, Jv) for t0 in sorted(nx)]} | "
              f"nxtQ {nxtQ} Q>=J {farrow[0]} xo {xo} yj {yj} yo {yo} xclean {xclean} yclean {yclean} | HGQ fails {hgq_fail} HG fails {hg_fail}")
        if frame and xo and yj and hgq_fail: fails.setdefault('WinOutQ', []).append(t)
        if frame and xo and yj and hg_fail: fails.setdefault('WinOut(HeadGap form)', []).append(t)
        if frame and xo and yo and hgq_fail: fails.setdefault('outputs both sides, HeadGapQ', []).append(t)
        if frame and xclean and yclean and hgq_fail: fails.setdefault('HeadGapQNxt (region HT window)', []).append(t)
        if frame and xclean and yclean and hg_fail: fails.setdefault('HeadGapNxt (region HT window)', []).append(t)
    print(f"   FAILURES: {fails}")
    return fails


if __name__ == '__main__':
    for p in sys.argv[1:]:
        d = json.load(open(p))
        if 'le' in d:
            m, join = to_corpus_model(d)
        else:
            m, join = d, None
        check(m, join, p.split('/')[-1])
