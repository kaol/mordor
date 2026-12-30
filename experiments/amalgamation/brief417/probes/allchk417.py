"""brief417 allchk417.py: independent check of the all-edges ARoute negation on a stored model: lists the internal edges
of S whose join j escapes R_1 and ↓a(R_1), and says which of them lie on a closed cycle of S's internal edge graph
(both ends strongly connected)."""
import sys
exec(open(__file__.replace('allchk417.py', 'vrf417.py')).read().split("print('lattice ok")[0])
S = d.get('S') or []
E = [(c, e) for c in S for e in S if edge(c, e)]
reach = {c: {e for (x, e) in E if x == c} for c in S}
ch = True
while ch:
    ch = False
    for c in S:
        new = set().union(*[reach[e] for e in reach[c]]) - reach[c] if reach[c] else set()
        if new: reach[c] |= new; ch = True
bad = [(c, e) for (c, e) in E if not (JN[lam[c]][lam[e]] in R[1] or any(le[JN[lam[c]][lam[e]]][A[y]] for y in R[1]))]
print('S cycle set:', all(any(edge(c, e) for e in S) for c in S), 'HU1', HU(1), 'escaping edges', bad,
      'on a closed cycle:', [(c, e) for (c, e) in bad if c in reach[e]])
