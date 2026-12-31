"""brief423 vrf423.py -- independent brute force for the brief423 columns, from the statements (uses lib423 only).
Input: model JSON with sets, F, S, sigma (successor map of ONE simple directed cycle C), k = 2.
Checks: F monotone; HU_0, HU_1; sigma is a single cycle over S of real edges between rows.  Then, with
m_i = c_i meet sigma(c_i) (edge atoms, cyclic order along C), J_C = join of the lines:
  gap1(y)  : no two cyclically consecutive edge atoms are both not <= y
  GOA  holds iff some flat z (F(bot,z) = bot) has z <= a(z) and gap1(a(z))        (lead; GapOneGfp(2))
  GO2  holds iff some y in R_2 has y <= F(y,y) and gap1(y)
  AJD  holds iff some flat z has z <= a(z) and every edge atom <= a(z)          (mutant, gap 0)
  GOF  holds iff some flat y has y <= F(y,y) and gap1(y)                           (mutant, flat level; => CGS1)
  CGA  holds iff some flat z has J_C <= a(z) or J_C <= a(a(z));  CGS iff some y in R_2 has J_C <= a(y)
  LGR  holds iff some CGA witness z has lam_c <= a(z) for a flat row c of C
  lemma: every y with y <= F(y,y) and gap1(y) has J_C <= a(y)  (brief423 GapOne lemma; reported, never assumed)
  DOMZ holds iff some flat z has DOM(z);  DOMA holds iff some flat z has DOM(a(z)): F(m_i,T) <= F(a(z),T) for all i, T = least F(a(z),.)-prefixed point >= J_C
  hc(y)    : J_C <= y v join{ c_{i+1} : m_i <= y }   (HingeCover; gap1(y) implies hc(y))
  HCA  holds iff some flat z has z <= a(z) and hc(a(z));  HC2: some y in R_2 with y <= F(y,y) and hc(y);
  HCF  holds iff some flat y has y <= F(y,y) and hc(y) (mutant => CGS1);  hc_lemma_ok: every diag y with hc(y) has J_C <= a(y)
  covJ(y)  : y v join{b1 : b0 -> b1 a row-graph edge (any rows), atom b0^b1 <= y, lam_b0 v lam_b1 <= J_C v y}
  HJ2  holds iff some y in R_2 has y <= F(y, J_C v y) and J_C <= covJ(y);  HJA: some flat z <= a(z) with J_C <= covJ(a(z));
  HJF  flat form of HJ2 (mutant);  hj_lemma_ok: every y with y <= F(y, J_C v y) and J_C <= covJ(y) has J_C <= a(y)
  hJ = height of J_C, H = height of top.
"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief423/probes')
from lib423 import Model, load


def check(d):
    M = Model(d); L = M.L; le, F, A, R, h = L.le, M.F, M.A, M.R, L.h
    sig = {int(a): b for a, b in d['sigma'].items()}
    rows = set(M.rows)
    edges_ok = all(c in rows and e in rows and e in M.edges_from(c) for c, e in sig.items())
    c0 = next(iter(sig)); C = [c0]
    while sig[C[-1]] != c0:
        C.append(sig[C[-1]]); assert len(C) <= len(sig)
    single = sorted(C) == sorted(sig) and sorted(sig) == sorted(d['S'])
    n = len(C)
    ms = [L.meet(C[i], C[(i + 1) % n]) for i in range(n)]
    J = L.joinall(M.lamd[c] for c in C)
    flat = sorted(R[1])
    gap1 = lambda y: not any(not le[ms[i]][y] and not le[ms[(i + 1) % n]][y] for i in range(n))
    diag = lambda y: le[y][F[y][y]]
    lemma_ok = all(le[J][A[y]] for y in range(L.n) if diag(y) and gap1(y))
    hc = lambda y: le[J][L.joinall([y] + [C[(i + 1) % n] for i in range(n) if le[ms[i]][y]])]
    hc_lemma_ok = all(le[J][A[y]] for y in range(L.n) if diag(y) and hc(y))
    E = [(b0, b1, L.meet(b0, b1)) for b0 in M.rows for b1 in M.edges_from(b0)]
    E = [(b0, b1, s) for b0, b1, s in E if h[s] == 1]
    lam = M.lamd
    def covJ(y):
        Jy = L.join(J, y)
        return L.joinall([y] + [b1 for b0, b1, s in E if le[s][y] and le[L.join(lam[b0], lam[b1])][Jy]])
    pre = lambda y: le[y][F[y][L.join(J, y)]]
    hj = lambda y: pre(y) and le[J][covJ(y)]
    hj_lemma_ok = all(le[J][A[y]] for y in range(L.n) if hj(y))
    def dom(y):
        T = M.least_prefixed_above(lambda x: F[y][x], J)
        return all(le[F[m][T]][F[y][T]] for m in ms)
    cga = [z for z in flat if le[J][A[z]] or le[J][A[A[z]]]]
    FR = [c for c in C if c in R[1]]
    return dict(HU0=M.HU(0), HU1=M.HU(1), edges_ok=edges_ok, single_cycle=single, cycle=C, atoms=ms,
                atoms_are_atoms=all(h[x] == 1 for x in ms), J=J, hJ=h[J], H=h[L.top],
                GOA=any(le[z][A[z]] and gap1(A[z]) for z in flat),
                GO2=any(diag(y) and gap1(y) for y in R[2]),
                AJD=any(le[z][A[z]] and all(le[m][A[z]] for m in ms) for z in flat),
                GOF=any(diag(y) and gap1(y) for y in flat),
                HCA=any(le[z][A[z]] and hc(A[z]) for z in flat), HC2=any(diag(y) and hc(y) for y in R[2]),
                HCF=any(diag(y) and hc(y) for y in flat), hc_lemma_ok=hc_lemma_ok,
                HJ2=any(hj(y) for y in R[2]), HJA=any(le[z][A[z]] and le[J][covJ(A[z])] for z in flat),
                HJF=any(hj(y) for y in flat), hj_lemma_ok=hj_lemma_ok,
                CGA=bool(cga), CGS=any(le[J][A[y]] for y in R[2]),
                LGR=any(le[M.lamd[c]][A[z]] for z in cga for c in FR),
                DOMA=any(dom(A[z]) for z in flat), DOMZ=any(dom(z) for z in flat), lemma_ok=lemma_ok,
                top_in_R2=L.top in R[2], R3_tight=max(h[z] for z in R[3]) <= 3)


if __name__ == '__main__':
    for p in sys.argv[1:]:
        print(p.split('/')[-1], check(load(p)))
