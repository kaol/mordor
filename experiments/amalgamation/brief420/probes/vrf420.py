"""brief420 vrf420.py: independent brute force (lib420, written from the statements) for cycle-atom models.
Input: model JSON with sets, F, S and sigma (successor map of ONE simple directed cycle).  Checks: F monotone (lib420),
HU_0/HU_1, every sigma-step is a real edge between rows (h = 2, q < lam_q; e != c, e <= lam_c, lam_e != lam_c), sigma is a
single cycle covering S; then s_C = join of c meet sigma(c), J_C = join of lam_c, and reports
  s_C in R_1 / R_2, J_C in R_2, CAG (J_C <= a(s_C)), whether the meet atoms are atoms, top in R_2, R_3 tight."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
def check(d):
    L = M(d); le, h = L.le, L.h
    sig = {int(a): b for a, b in d['sigma'].items()}
    rows = set(L.rows())
    ok_edges = all(c in rows and e in rows and e in L.edges_from(c) for c, e in sig.items())
    c0 = next(iter(sig)); seq = [c0]
    while sig[seq[-1]] != c0: seq.append(sig[seq[-1]]); assert len(seq) <= len(sig)
    single = sorted(seq) == sorted(sig) and sorted(sig) == sorted(d['S'])
    ms = [L.meet(c, sig[c]) for c in seq]
    s = L.bot
    for x in ms: s = L.join(s, x)
    J = L.bot
    for c in seq: J = L.join(J, L.lam(c))
    R = L.stages(3)
    return dict(HU0=L.HU(0), HU1=L.HU(1), edges_ok=ok_edges, single_cycle=single, cycle=seq, atoms=ms,
                atoms_are_atoms=all(h[x] == 1 for x in ms), s=s, h_s=h[s], s_in_R1=s in R[1], s_in_R2=s in R[2],
                J=J, J_in_R2=J in R[2], CAG=le[J][L.a(s)], s_aroute=any(le[s][L.a(y)] for y in R[1]),
                top_in_R2=L.top in R[2], R3_tight=max(h[z] for z in R[3]) <= 3, aBot=L.a(L.bot) == L.bot)
if __name__ == '__main__':
    for p in sys.argv[1:]:
        d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
        print(p.split('/')[-1], check(d))
