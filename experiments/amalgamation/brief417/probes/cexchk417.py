"""brief417 cexchk417.py: brute-force check of the k = 2 statements of this brief on a stored model (sets, F, k, S),
built on vrf417.py's independent recomputation (subset order, Kleene a/b, stages by definition, lines by descent).
Prints, for the stored S (which must be a cycle set): HU1, R_3 tight, top in R_2, and whether each statement's
conclusion holds for S:
  EJS2    some internal edge c -> e of S has lam_c v lam_e in R_2              (EdgeJoinStage_2)
  AROUTE  some internal edge join in R_1 or below a(y) for some y in R_1        (ARoute)
  FLATBEL some internal edge join j and y in R_1 with y <= j <= a(y)            (FlatBelow)
  FLATGFP some y in R_1 with h(a(y)) >= 4                                        (FlatGfp conclusion; AH_1 fails)
  FLATGFPJ some y in R_1, y <= J = join of the lines of S, with h(a(y)) >= 4     (FlatGfpJ)
  FLATCAP some y in R_1 above two distinct rows of S with h(a(y)) >= 4           (AHP1 form)"""
import sys
exec(open(__file__.replace('cexchk417.py', 'vrf417.py')).read().split("print('lattice ok")[0])
assert K == 2
S = d.get('S') or []
ok = bool(S) and all(c in lam for c in S) and all(any(edge(c, e) for e in S) for c in S)
print(sys.argv[1].split('/')[-1], ' S =', S, ' cycle set:', ok, ' HU1:', HU(1), ' R_3 tight:', EH(3), ' top in R_2:', top in R[2])
E = [(c, e, JN[lam[c]][lam[e]]) for c in S for e in S if edge(c, e)]
J = bot
for c in S: J = JN[J][lam[c]]
st = {
 'EJS2': any(j in R[2] for _, _, j in E),
 'AROUTE': any(j in R[1] or any(le[j][A[y]] for y in R[1]) for _, _, j in E),
 'FLATBEL': any(le[y][j] and le[j][A[y]] for _, _, j in E for y in R[1]),
 'FLATGFP': any(h[A[y]] >= 4 for y in R[1]),
 'FLATGFPJ': any(h[A[y]] >= 4 and le[y][J] for y in R[1]),
 'FLATCAP': any(h[A[y]] >= 4 and sum(1 for c in S if le[c][y]) >= 2 for y in R[1]),
}
print('  conclusion holds for S:', st)
