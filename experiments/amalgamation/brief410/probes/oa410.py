"""brief410: one-atom closed sub-cycles. For a model and S: list the closed subsets C of S (every row with an S-successor
and an S-predecessor inside C) all of whose rows lie above one atom s (exhaustive over subsets of the rows above s)."""
import itertools
def closed_one_atom(M, S):
    res = []
    for s in M.atoms():
        up = [c for c in S if M.le[s][c]]
        # greatest closed subset of 'up' (iteratively remove rows lacking succ/pred inside): exists iff nonempty
        C = set(up)
        ch = True
        while ch:
            ch = False
            for c in list(C):
                if not any(M.edge(c, e) for e in C) or not any(M.edge(p, c) for p in C):
                    C.discard(c); ch = True
        if C: res.append((s, sorted(C)))
    return res
