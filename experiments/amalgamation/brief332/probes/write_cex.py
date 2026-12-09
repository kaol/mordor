# Briefer run 33: re-verify the two refuting models definitionally (mdl.py, independent of the SAT encoding) and write cex/.
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M
from widths import width
B = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def lpp(m, J):
    c = [t for t in range(m.n) if m.le[J][t] and m.le[m.phi[t]][t]]
    return m.meet_all(c)

def coords(m):
    return {'|L|': m.n, 'H': m.h[m.top], 'width': width(m.L)}

# 1. LppCert / LppFix / LppB / JZR1 (exact search, run 5, s281's lattice)
r = json.load(open(f'{B}/runs/r5/ks_LPC_file_s281.json_noCG_noPJ_noUnbB.json'))[0]
m = M(r['sets'], r['F']); assert m.mono() and m.W0()
c, d = 1, 2; J = m.L.join[c][d]; T = lpp(m, J); Bm = m.B(c, d); fx = m.fixset()
assert m.lam(c) == d and m.lam(d) == c and m.h[J] == 2 and J in m.Zs and T == J
assert not m.cert1(T) and m.phi[T] == m.bot and not (m.phi[T] in fx)          # LppCert fails
assert not any(m.le[q][T] for q in fx)                                           # LppFix fails (S = {c, d} sink)
assert Bm not in (T, m.phi[T])                                                   # LppB fails
assert not m.le[J][Bm]                                                           # JZR1 fails (J in Z, not R1)
assert not m.le[c][m.U(c)] and not m.le[d][m.U(d)]                               # non-mixed R2
assert Bm == 4 and 4 in fx and m.cert1(Bm)                                       # BCert holds here
S = m.clos({c}); assert set(S) == {1, 2}
out = dict(sets=r['sets'], F=r['F'], coords=coords(m),
  statement=("Refutes (W0, NoFix/CG not imposed) LppCert: for every 2-cycle (c,d) of atom landings, T = lpp(c v d) "
             "(least phi-prefixed element above c v d) is in Z and a Cert1 row, or phi(T) is a mu-fixed atom; "
             "LppFix: for every fix-free K-closed colour set S some mu-fixed atom lies below lpp(J_S), J_S = join of S; "
             "LppB: B = U ^ V in {T, phi(T)}; JZR1: c v d in Z implies c v d <= B (R1)."),
  anatomy=dict(cycle=[c, d], J=J, h_J=2, J_in_Z=True, lam_J=m.lam(J), lam_J_in_Z=m.lam(J) in m.Zs, T=T, U=m.U(c), V=m.U(d),
               B=Bm, B_mu_fixed=True, fixed=sorted(fx), regime='non-mixed R2 with c v d in Z (R2z)', c_le_U=False, d_le_V=False,
               rows={x: m.desc(x)[:m.lidx(x) + 1] for x in (c, d, J, Bm)}),
  source='briefer run 33 exact run 5 (b33_probe.py LPC,LPZ,LPB file s281.json noCG noUnb noPJ); lattice of bank s281')
json.dump(out, open(f'{B}/cex/b33_lppcert_s281lat_h12.json', 'w'))
print('cex 1', out['coords'], out['anatomy']['regime'])

# 2. SC (full): every fix-free K-closed colour set S has M_S = meet of last-highs a Cert1 row (samples only; stored model)
r = json.load(open(f'{B}/runs/scfull_cex_samples.json'))[0]
m = M(r['sets'], r['F']); assert m.mono() and m.W0()
S = r['S']; fx = m.fixset(); assert not (set(S) & fx) and set(m.clos(set(S))) == set(S)
MS = m.meet_all([m.U(c) for c in S]); assert not m.cert1(MS)
sinks = [sorted(T) for T in {frozenset(m.clos({c})) for c in m.cols()} if all(set(m.clos({e})) == set(T) for e in T)]
out = dict(sets=r['sets'], F=r['F'], coords=coords(m),
  statement=("Refutes SC-full (W0, NoFix/CG not imposed): for every nonempty fix-free K-closed colour set S, "
             "M_S = meet over c in S of U_c (last high descent element of row c) is a Cert1 row. "
             "S here is closed but not a sink; on its sink (the 2-cycle) M is Cert1 (SC_min holds)."),
  anatomy=dict(S=S, M_S=MS, h_MS=m.h[MS], lam={c: m.lam(c) for c in S}, U={c: m.U(c) for c in S}, cyc2=m.cyc2(),
               fixed=sorted(fx), sinks=sinks),
  source=r['src'] + ' (stored model; found by definitional scan, samples only)')
json.dump(out, open(f'{B}/cex/b33_scfull_closed_h8.json', 'w'))
print('cex 2', out['coords'], out['anatomy'])
