"""brief431 STORED-MODEL CHECKS (bank replay; not search evidence).
For every stored model with a chosen cycle (sigma) and J_C = top, print the world flags and the candidate columns:
  TC   TopCore: some flat z with F(a z, top) = top
  UF   F(u, top) = top, u = F(bot, top)
  AU   some flat z with u <= a(z)                                     (refuted §430)
  HA   some flat z with every edge atom m_i <= u below a(z)
  BHA  some flat z with m_i <= a(z) for every BLOCKED edge i (c_{i+1} meet u <= m_i)
  EA   some edge atom m_i with F(a(m_i), top) = top                   (edge-atom gfp in U)
  TA   some flat trace atom t with F(a(t), top) = top
  HEC  some flat z such that every edge i has c_{i+1} <= m_i v F(a z, top)   (normal form, should equal TC)
  PROP per-edge cover fact: every edge with m_i not<= u has c_{i+1} <= m_i v u
"""
import sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib431 import load, Model, Cyc, world


def analyse(m):
    M = Model(m)
    C = Cyc(M, m['sigma'])
    W = world(M, C)
    F, le, top, bot = M.F, M.le, M.top, M.bot
    u = F[bot][top]
    flat = sorted(W['flat'])
    inU = lambda y: F[y][top] == top
    N = C.N
    blocked = [i for i in range(N) if le[M.meet(C.row(i + 1), u)][C.atom(i)]]
    hubat = [i for i in range(N) if le[C.atom(i)][u]]
    wit = [z for z in flat if inU(M.a(z))]
    r = dict(N=N, simple=W['simple'], Jtop=W['Jtop'], HU0=W['HU0'], HU1=W['HU1'], XT=W['XT'], XE=W['XE'],
             hu=M.h[u], UF=inU(u), TC=bool(wit))
    r['AU'] = any(le[u][M.a(z)] for z in flat)
    r['HA'] = any(all(le[C.atom(i)][M.a(z)] for i in hubat) for z in flat)
    r['BHA'] = any(all(le[C.atom(i)][M.a(z)] for i in blocked) for z in flat)
    r['EA'] = any(inU(M.a(t)) for t in set(C.m))
    r['TA'] = any(inU(M.a(t)) for t in C.trace if t in W['flat'])
    r['HEC'] = any(all(le[C.row(i + 1)][M.join(C.atom(i), F[M.a(z)][top])] for i in range(N)) for z in flat)
    r['PROP'] = all(le[C.row(i + 1)][M.join(C.atom(i), u)] for i in range(N) if not le[C.atom(i)][u])
    r['nblocked'] = len(blocked)
    r['nhub'] = len(hubat)
    r['distinct_m'] = len(set(C.m))
    r['wit_h'] = sorted({M.h[z] for z in wit})
    return r


if __name__ == '__main__':
    files = sys.argv[1:] or sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json'))
    for f in files:
        try:
            m = load(f)
        except Exception:
            continue
        if not isinstance(m, dict) or not m.get('sigma') or 'F' not in m:
            continue
        try:
            r = analyse(m)
        except Exception as e:
            print(os.path.basename(f), 'ERR', e)
            continue
        if not r['Jtop']:
            continue
        print(os.path.basename(f), r)
