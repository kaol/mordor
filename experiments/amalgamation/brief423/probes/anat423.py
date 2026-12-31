"""SAMPLES ONLY (suggests candidates; never evidence).  For every stored model (runs/models_in.json) with HU_1 and every
simple directed cycle C of rows of length <= 8 in the FULL row edge graph: J_C, edge atoms m_i = c_i meet c_{i+1},
flat rows, and per flat z: whether z is a CGA witness (J_C <= a(z) or a(a(z))) and a LineGfpRow witness.
Also:
  PSI   : T_psi = least Phi_C-prefixed point above J_C, Phi_C(x) = join_i F(m_i, x); claim (by hand): T_psi = Phi_C(T_psi)
          when the edge atoms are not all equal (distributive).  Checked by assert-count.
  DOMA  : some flat z with DOM(a(z)): F(m_i, T) <= F(a(z), T) for all i, T = least F(a(z),.)-prefixed point >= J_C.
  DOMZ  : some flat z with DOM(z).
  named action witnesses: z = c (flat row), z = lam_c, z = b(lam_c), z = F(c, lam_c), ...
"""
import json, sys, hashlib, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief423/probes')
from lib423 import Lat, Model, simple_cycles, load

paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief423/runs/models_in.json')) + sys.argv[1:]
st = collections.Counter()
lats = {}
seen = set()
ex = collections.defaultdict(list)
def bump(k, info=None):
    st[k] += 1
    if info is not None and len(ex[k]) < 3: ex[k].append(info)
for p in paths:
    d = load(p)
    key = hashlib.md5(json.dumps([d['sets'], d['F']]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key)
    lk = tuple(d['sets'])
    if lk not in lats: lats[lk] = Lat(d['sets'])
    M = Model(d, lats[lk]); L = M.L; le, F, A, R, h = L.le, M.F, M.A, M.R, L.h
    if not M.HU(1): bump('model not HU1'); continue
    bump('models')
    adj = {c: M.edges_from(c) for c in M.rows}
    cyc = simple_cycles(sorted(M.rows), adj, maxlen=8, cap=3000)
    flat = sorted(R[1])
    tag = p.split('/')[-1]
    for C in cyc:
        bump('cycles')
        n = len(C)
        ms = [L.meet(C[i], C[(i + 1) % n]) for i in range(n)]
        if any(h[x] != 1 for x in ms): bump('non-atom edge meet'); continue
        lam = {c: M.lamd[c] for c in C}
        J = L.joinall(lam.values())
        sC = L.joinall(ms)
        FR = [c for c in C if c in R[1]]
        cga = [z for z in flat if le[J][A[z]] or le[J][A[A[z]]]]
        lgr = [z for z in cga if any(le[lam[c]][A[z]] for c in FR)]
        if not cga: bump('CGA FAILS', (tag, C))
        if not lgr: bump('LGR FAILS', (tag, C))
        phi = lambda x: L.joinall(F[m][x] for m in ms)
        Tp = M.least_prefixed_above(phi, J)
        if len(set(ms)) > 1:
            if phi(Tp) == Tp: bump('PSI: T_psi Phi-fixed')
            else: bump('PSI FAILS', (tag, C))
        def dom(y):
            T = M.least_prefixed_above(lambda x: F[y][x], J)
            r = all(le[F[m][T]][F[y][T]] for m in ms)
            if r and len(set(ms)) > 1: assert le[J][A[y]], 'dom lemma violated'
            return r
        doma = [z for z in flat if dom(A[z])]
        domz = [z for z in flat if dom(z)]
        bump('DOMA holds' if doma else 'DOMA fails', None if doma else (tag, C))
        bump('DOMZ holds' if domz else 'DOMZ fails')
        bump('DOM(A or Z) holds' if (doma or domz) else 'DOM(A or Z) fails', None if (doma or domz) else (tag, C))
        # psi-transfer: some y in R_2 with T_psi <= a(y); some flat z with T_psi <= a(a(z)) or a(z)
        bump('TPSI in a(R2)' if any(le[Tp][A[y]] for y in R[2]) else 'TPSI not in a(R2)')
        bump('TPSI <= aa(flat)' if any(le[Tp][A[A[z]]] or le[Tp][A[z]] for z in flat) else 'TPSI not <= aa(flat)', None)
        bump('J<T_psi' if Tp != J else 'J=T_psi')
        # action witnesses
        for c in FR:
            lc = lam[c]
            bump('flat row: line flat' if lc in R[1] else 'flat row: line NOT flat')
        def anyw(zs):
            return any(z in R[1] and (le[J][A[z]] or le[J][A[A[z]]]) for z in zs)
        bump('W: z=c flat row ' + str(anyw(FR)))
        bump('W: z=lam_c (c flat) ' + str(anyw([lam[c] for c in FR])))
        bump('W: z=lam_c any c ' + str(anyw([lam[c] for c in C])))
        bump('W: z=b(lam_c) ' + str(anyw([M.B[lam[c]] for c in C])))
        bump('W: z = max flat <= lam_c (c flat) ' + str(anyw([z for c in FR for z in flat if le[z][lam[c]]])))
        # witness heights / relation to lam
        hs = collections.Counter(h[z] for z in lgr)
        for hh in hs: bump(f'LGR witness height {hh} occurs')
        if lgr:
            bump('some LGR witness z <= a(z) ' + str(any(le[z][A[z]] for z in lgr)))
            bump('some LGR witness with J<=a(a(z)) and z<=lam_c ' + str(any(le[z][lam[c]] and le[lam[c]][A[z]] for z in lgr for c in FR)))
            bump('some LGR witness = lam_c ' + str(any(z == lam[c] for z in lgr for c in FR)))
            bump('some LGR witness a(z) = lam_c ' + str(any(A[z] == lam[c] for z in lgr for c in FR)))
print('models/cycles:', dict(sorted(st.items())))
for k, v in ex.items(): print('EX', k, v)
