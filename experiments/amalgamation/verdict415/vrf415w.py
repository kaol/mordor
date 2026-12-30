"""§34.3z⁴¹⁵ worker replay (not the brief's vrf415): combines vrf405 (stages, bridges, ChainCross_2, HU_0/HU_1),
vrf410 (BJ via prefixed x with J !<= x, JOut, HO, OAF, distributivity) and vrf412 (PHub, RowFloor), and adds
(i) the lattice is a lattice (unique least upper bounds) and F is monotone in both arguments,
(ii) FlatCross (every column-J chain point not above J is flat),
(iii) EJ2: the internal edges c -> e of S (e != c, e <= lam_c, lam_e != lam_c) whose join lam_c v lam_e is NOT in R_2."""
import json, sys
sys.path.insert(0, '.')
from vrf405 import load, check as c405
from vrf412 import check as c412
def check(m):
    S = m['S']; L = load(m); F, le, h, n, lam, jn, R = L['F'], L['le'], L['h'], L['n'], L['lam'], L['join'], L['R']
    lat = all(sum(1 for z in range(n) if le[x][z] and le[y][z] and all(le[z][w] for w in range(n) if le[x][w] and le[y][w])) == 1
              for x in range(n) for y in range(n))
    mono = all(le[F[x][y]][F[x2][y]] for x in range(n) for x2 in range(n) if le[x][x2] for y in range(n)) and \
           all(le[F[x][y]][F[x][y2]] for x in range(n) for y in range(n) for y2 in range(n) if le[y][y2])
    r5 = c405(m); r12 = c412(m, S)
    J = r5['J']; bot = L['bot']
    edges = [(c, e) for c in S for e in S if e != c and le[e][lam(c)] and lam(e) != lam(c)]
    ej_out = [(c, e, jn(lam(c), lam(e))) for (c, e) in edges if jn(lam(c), lam(e)) not in R[2]]
    flatcross = all(le[J][w] or F[bot][w] == bot for w in r5['chain'])
    return dict(lattice=lat, monotone=mono, S_ok=r5['S_ok'], closed=r12['closed'], HU0=r5['HU0'], HU1=r5['HU1'],
                J=J, Jtop=r5['Jtop'], hJ=r12['hJ'], distributive=r12['distributive'],
                BJ_witnesses=r12['xs'][:4], BJ=not r12['xs'], HO_fail=len(r12['HO_fail']), JOut_fail=r12['JOut_fail'],
                OAF_viol=len(r12['OAF_violations']), aBot=r5['aBot'], bTop=r5['bTop'], chain=r5['chain'],
                JoinPost0=r5['JoinPost0'], FlatCross=flatcross, JBridge=r5['JBridge'], GfpBridge=r5['JARoute'],
                JoinStage2=r5['JoinStage2'], JoinStage3=r5['JoinStage3'], ChainCross2=r5['ChainCross2'],
                TopIn2=r5['TopIn2'], R3_is_L=len(R[3]) == n, edges=len(edges), EJ2_out=ej_out,
                PHub_fail=r12['PHub_fail'], RowFloor_fail=r12['RowFloor_fail'])
if __name__ == '__main__':
    for p in sys.argv[1:]:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        print(p.split('/')[-1], check(m), flush=True)
