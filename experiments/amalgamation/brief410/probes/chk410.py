#!/usr/bin/env python3
"""brief410 chk410.py: standalone brute-force check of a stored model {sets, F, k, S[, x]} against the statements of
brief run 62, written directly from the definitions (imports nothing from lat410/oa410/dark410/enc410).
Prints: lattice/monotonicity checks, rows, lines, edges, S cycle set, HU_0, J, b(J), BJ, the prefixed points x of
column J with J !<= x, and the hypotheses OAF (by enumeration of ALL subsets of S), JOut, PJ, HO (all prefixed T),
AllLow, closedness, source rows."""
import json, sys, itertools
d = json.load(open(sys.argv[1])); d = d[0] if isinstance(d, list) else d
st, F, S = d['sets'], d['F'], d['S']; n = len(st)
leq = lambda a, b: st[a] & ~st[b] == 0
def lub(a, b):
    u = [z for z in range(n) if leq(a, z) and leq(b, z)]; m = [z for z in u if all(leq(z, w) for w in u)]
    assert len(m) == 1, 'no lub'; return m[0]
def glb(a, b):
    u = [z for z in range(n) if leq(z, a) and leq(z, b)]; m = [z for z in u if all(leq(w, z) for w in u)]
    assert len(m) == 1, 'no glb'; return m[0]
for a in range(n):
    for b in range(n): lub(a, b); glb(a, b)
bot = next(z for z in range(n) if all(leq(z, w) for w in range(n))); top = next(z for z in range(n) if all(leq(w, z) for w in range(n)))
def height(z):
    below = [w for w in range(n) if leq(w, z) and w != z]
    return 0 if not below else 1 + max(height(w) for w in below)
H = [height(z) for z in range(n)]
mono = all(leq(F[a][y], F[b][y]) and leq(F[y][a], F[y][b]) for a in range(n) for b in range(n) if leq(a, b) for y in range(n))
print('lattice ok; n', n, 'height', H[top], 'monotone', mono)
def line(q):
    w, seen = top, set()
    while H[w] > 3:
        if w in seen: return None
        seen.add(w); w = F[q][w]
    return w
R = [q for q in range(n) if H[q] == 2 and line(q) is not None and leq(q, line(q)) and q != line(q)]
E = lambda c, e: e != c and leq(e, line(c)) and line(e) != line(c)
atoms = [z for z in range(n) if H[z] == 1]
print('S', S, 'rows', all(c in R for c in S), 'cycle set', all(any(E(c, e) for e in S) for c in S))
print('lines', {c: line(c) for c in S}, 'edges', [(p, c) for p in S for c in S if E(p, c)])
HU0 = all(F[bot][B] != bot for B in range(n) if H[B] >= 4)
J = bot
for c in S: J = lub(J, line(c))
b = bot
while F[b][J] != b: b = F[b][J]
print('HU0', HU0, 'J', J, 'h(J)', H[J], 'b(J)', b, 'BJ', leq(J, b))
xs = [x for x in range(n) if leq(F[x][J], x) and not leq(J, x)]
print('column-J prefixed x with J !<= x:', xs, ' stored x:', d.get('x'))
# OAF by enumeration of all subsets
bad = []
for t in atoms:
    up = [c for c in S if leq(t, c)]
    for r in range(1, len(up) + 1):
        for C in itertools.combinations(up, r):
            if all(any(E(c, e) for e in C) and any(E(p, c) for p in C) for c in C): bad.append((t, C))
print('OAF (no one-atom closed sub-cycle, all subsets enumerated):', not bad, bad[:3])
items = [(p, c, t) for p in S for c in S if E(p, c) and not leq(line(c), line(p)) for t in atoms if leq(t, p) and leq(t, c)]
def cl(t, A):
    w = A
    while True:
        w2 = lub(w, lub(A, F[t][w]))
        if w2 == w: return w
        w = w2
print('JOut:', all(leq(c, lub(F[t][J], t)) for (p, c, t) in items), ' PJ:', leq(F[bot][J], J))
hofail = [(p, c, t, T) for (p, c, t) in items for T in range(n)
          if leq(lub(line(p), line(c)), T) and leq(F[t][T], T) and not leq(c, lub(F[t][T], t))]
print('HO (all prefixed T):', not hofail, 'failing items:', sorted({(p, c, t) for (p, c, t, T) in hofail}))
print('AllLow (meet-atom hinge tops below J):', all(leq(cl(t, lub(line(p), line(c))), J) for (p, c, t) in items))
print('closed:', all(any(E(p, c) for p in S) for c in S), ' source rows:', [c for c in S if not any(E(p, c) for p in S)])
print('distributive:', all(glb(a, lub(b2, c2)) == lub(glb(a, b2), glb(a, c2)) for a in range(n) for b2 in range(n) for c2 in range(n)))
