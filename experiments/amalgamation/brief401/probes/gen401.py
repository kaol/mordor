#!/usr/bin/env python3
"""brief401 gen401.py: the "generic triangle" model, built by hand (no solver).

Lattice: a sublattice of the Boolean lattice B_7 = subsets of {1..7} (union / intersection), closed under both.
Named points (subsets written as digit strings):
  atoms t1 = 1, t2 = 2, t3 = 3;  junctions j31 = 13, j12 = 12, j23 = 23;  interior rows a = 14, b = 25, c = 36
  lines lam_j31 = 134, lam_a = 124, lam_j12 = 125, lam_b = 235, lam_j23 = 236, lam_c = 136
  Pi = 123, P_a = 1234, P_b = 1235, P_c = 1236;  J_t1 = 12345, J_t2 = 12356, J_t3 = 12346;  J = 123456;  top = 1234567
F on the first arguments X = {bot, t1, t2, t3, six rows}:
  row q with d_q = P (P_a for j31, a; P_b for j12, b; P_c for j23, c):  F(q, y) = lam_q if y <= d_q else d_q
     so the descent of q is top -> d_q (height 4) -> lam_q (height 3): lam_q is the landing.
  F(bot, y) = Pi if y = top else bot                        (u = F(bot, top) = Pi >= t1, t2, t3)
  F(t, y)   = Pi if y = top; j_t if y >= W_t (y != top); bot otherwise,
     with (t, j_t, W_t) = (t1, j12, 1245), (t2, j23, 2356), (t3, j31, 1346): W_t = lam_x v lam_y of t's carried edge
     x -> y, and j_t = its target.  This makes region HT hold at the three carried edges.
F is extended to every first argument by F(x, y) = join {F(x', y) : x' in X, x' <= x} (monotone in both arguments).
Variant 'noht': F(t, y) = Pi if y = top else bot (no region HT).
usage: gen401.py out.json [noht] [full]     (full = all of B_7, else the generated sublattice)
"""
import json
import sys
from itertools import combinations

out = sys.argv[1]
NOHT = 'noht' in sys.argv[2:]
FULL = 'full' in sys.argv[2:]


def S(s):
    return frozenset(int(ch) for ch in s)


BOT, TOP = frozenset(), S('1234567')
t1, t2, t3 = S('1'), S('2'), S('3')
j31, a, j12, b, j23, c = S('13'), S('14'), S('12'), S('25'), S('23'), S('36')
lam = {j31: S('134'), a: S('124'), j12: S('125'), b: S('235'), j23: S('236'), c: S('136')}
Pi = S('123')
Pa, Pb, Pc = S('1234'), S('1235'), S('1236')
d = {j31: Pa, a: Pa, j12: Pb, b: Pb, j23: Pc, c: Pc}
car = {t1: (j12, S('1245')), t2: (j23, S('2356')), t3: (j31, S('1346'))}
rows = [j31, a, j12, b, j23, c]
X = [BOT, t1, t2, t3] + rows

gens = set([BOT, TOP, Pi, Pa, Pb, Pc, S('12345'), S('12356'), S('12346'), S('123456')] + X + list(lam.values())
           + [w for (_, w) in car.values()])
if FULL:
    L = set(frozenset(cmb) for r in range(8) for cmb in combinations(range(1, 8), r))
else:
    L = set(gens)
    changed = True
    while changed:
        changed = False
        for x in list(L):
            for y in list(L):
                for z in (x | y, x & y):
                    if z not in L:
                        L.add(z); changed = True
L = sorted(L, key=lambda s: (len(s), sorted(s)))
idx = {s: i for i, s in enumerate(L)}


def Fx(x, y):
    if x == BOT:
        return Pi if y == TOP else BOT
    if x in (t1, t2, t3):
        if y == TOP:
            return Pi
        jt, W = car[x]
        if not NOHT and W <= y:
            return jt
        return BOT
    if x in d:
        return lam[x] if y <= d[x] else d[x]
    raise KeyError


def Fall(x, y):
    r = BOT
    for xp in X:
        if xp <= x:
            r = r | Fx(xp, y)
    assert r in idx, ('F value not in lattice', sorted(r))
    return r


n = len(L)
F = [[idx[Fall(L[i], L[j])] for j in range(n)] for i in range(n)]
sets = [sum(1 << (e - 1) for e in s) for s in L]
model = dict(col='gen401' + ('_noht' if NOHT else ''), variant='brief401', spec='hand construction gen401.py', idx=0,
             sets=sets, F=F, k=2, S=sorted(idx[q] for q in rows),
             roles={nm: idx[v] for nm, v in dict(bot=BOT, top=TOP, t1=t1, t2=t2, t3=t3, j31=j31, a=a, j12=j12, b=b,
                                                 j23=j23, c=c).items()},
             source='brief401 gen401.py: sublattice of B_7 (subset order on the masks), F by hand')
json.dump(model, open(out, 'w'))
print('wrote', out, 'n =', n, 'roles', model['roles'])
print('elements:', ' '.join(''.join(str(e) for e in sorted(s)) or '0' for s in L))
