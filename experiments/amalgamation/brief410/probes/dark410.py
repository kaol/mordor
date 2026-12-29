"""brief410 dark410.py: brute-force 'dark closed sub-cycle' test, written from the statement.
For a model (lat410.Model), a cycle set S and a point x: an edge p -> c inside S is DARK at x iff every atom t <= p ^ c
satisfies t !<= x (change edges, p ^ c = bot, count as dark).  A DARK CLOSED SUB-CYCLE at x is a nonempty C subset of S in
which every member has a successor and a predecessor in C along dark edges.  The greatest such C is computed by peeling."""
def dark_edge(M, p, c, x):
    return all(not M.le[t][x] for t in M.atoms() if M.le[t][p] and M.le[t][c])
def dark_core(M, x, S=None):
    S = list(M.S if S is None else S)
    C = set(S)
    while True:
        D = {c for c in C if any(M.edge(c, e) and dark_edge(M, c, e, x) for e in C)
             and any(M.edge(d, c) and dark_edge(M, d, c, x) for d in C)}
        if D == C: return sorted(C)
        C = D
def propagation(M, x, S=None):
    """every hinge item (p, c, t) with t <= x has c <= x"""
    return all(M.le[c][x] for (p, c, t, U) in M.hinge_items(S) if M.le[t][x])
