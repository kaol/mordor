"""brief run 31 (samples only): for W+ ∧ NoFix ∧ NoStar models, per sink S of K (closure of a colour that is minimal):
list the D_p violators among frontier PJs of K-edge bad pairs inside S, and whether each lies above a colour OUTSIDE S
(SKUout) or only above colours of S (SKUin)."""
import sys, os, collections; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kan import analyse, load; from check31 import inner_and_ends
tot = collections.Counter()
for p in sys.argv[1:]:
    for k, m in enumerate(load(p)):
        A = analyse(m['sets'], m['F']); le, h, Z, lam = A['le'], A['h'], A['Z'], A['lam']; cols = A['cols']
        PJ = {z for z in Z if h[z] == 2 and sum(le[c][z] for c in cols) >= 2}
        clo = {}
        for c0 in cols:
            S = {c0}; st = [c0]
            while st:
                x = st.pop()
                for y in A['K'][x]:
                    if y not in S: S.add(y); st.append(y)
            clo[c0] = frozenset(S)
        sinks = {S for S in clo.values() if all(clo[c] == S for c in S)}
        for S in sinks:
            kb = [P for P in {frozenset(e) for e in A['badk']} if P <= S]
            viol = {z for P in kb for z in inner_and_ends(A, min(P), max(P)) if z in PJ and not A['dp'](z)}
            out = {z for z in viol if any(le[e][z] and e not in S for e in cols)}
            tot['sinks'] += 1; tot['SKU holds'] += bool(viol); tot['SKUout holds'] += bool(out); tot['SKUin holds'] += bool(viol - out)
            print(os.path.basename(p), k, 'sink', sorted(S), 'kbad', [sorted(P) for P in kb], 'viol', sorted(viol), 'above outside colour', sorted(out))
print(dict(tot))
