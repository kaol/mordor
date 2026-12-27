#!/usr/bin/env python3
"""brief403 chk403.py: second, minimal brute-force checker written from the statements (shares no code with bf403.py,
the testers or any earlier checker).  Input: cex JSON with keys sets (bitmasks, subset order), F, k (= 2), S (row list).
Checks: lattice (unique bot/top, all joins), F monotone in both arguments; heights = longest chains; landings
lam_q = first point of height <= 3 on (F q)^i top; S nonempty, rows (h = 2, q < lam_q), every member has an S-successor
(e != c, e <= lam_c, lam_e != lam_c); HU_0, HU_1 (no s of height <= j, high B >= s, F(s,B) <= s); a(bot);
J = join of the lines of S, p = F(bot, J); stages R_0..R_3 by the definition; and prints the verdict of each statement:
  JFlat: F(bot,p) = bot   JoinPost0: J <= F(p,J)   PS2: p in R_2   U2: F(bot,top) in R_2   JS2: J in R_2   JS3: J in R_3
  ChainCross_i: every point of the column-J chain x0 = bot, x_{j+1} = F(x_j, J) lies in R_i or above J
  JA_p: J <= a(p)        JoinPost0_p hypothesis: HU_0 and HT at every atom <= p.
usage: chk403.py cex.json ..."""
import json, sys
for fn in sys.argv[1:]:
    m = json.load(open(fn)); X = m['sets']; F = m['F']; n = len(X); S = m['S']
    leq = lambda i, j: X[i] | X[j] == X[j]
    bot = min(range(n), key=lambda i: bin(X[i]).count('1')); top = max(range(n), key=lambda i: bin(X[i]).count('1'))
    assert all(leq(bot, i) and leq(i, top) for i in range(n))
    def J2(i, j):
        ub = [x for x in range(n) if leq(i, x) and leq(j, x)]
        l = [x for x in ub if all(leq(x, y) for y in ub)]; assert len(l) == 1; return l[0]
    assert all(leq(F[x][y], F[x2][y2]) for x in range(n) for x2 in range(n) if leq(x, x2) for y in range(n) for y2 in range(n) if leq(y, y2))
    ht = {}
    def hh(x):
        if x not in ht: ht[x] = max([hh(y) + 1 for y in range(n) if y != x and leq(y, x)], default=0)
        return ht[x]
    def lam(q):
        y = top
        for _ in range(n + 2):
            if hh(y) <= 3: return y
            y = F[q][y]
        return None
    rows = {q for q in range(n) if hh(q) == 2 and lam(q) is not None and leq(q, lam(q)) and lam(q) != q}
    ed = lambda c, e: c != e and leq(e, lam(c)) and lam(e) != lam(c)
    assert S and set(S) <= rows and all(any(ed(c, e) for e in S) for c in S), 'S is not a cycle set'
    hu = lambda j: all(not leq(F[s][B], s) for s in range(n) if hh(s) <= j for B in range(n) if hh(B) >= 4 and leq(s, B))
    def gfp(x):
        y = top
        while F[x][y] != y: y = F[x][y]
        return y
    def lfp(y):
        x = bot
        while F[x][y] != x: x = F[x][y]
        return x
    R = [{bot}]
    for _ in range(3):
        D = R[-1]; G = D | {gfp(x) for x in D} | {y for y in range(n) if lfp(y) in D}
        R.append({w for w in range(n) if any(leq(w, g) for g in G)})
    J = bot
    for c in S: J = J2(J, lam(c))
    p = F[bot][J]; u = F[bot][top]
    ch = [bot]
    while F[ch[-1]][J] != ch[-1]: ch.append(F[ch[-1]][J])
    cc = {i: all(x in R[i] or leq(J, x) for x in ch) for i in (1, 2)}
    htp = all(not leq(F[t][B], t) for t in range(n) if hh(t) == 1 and leq(t, p) for B in range(n) if hh(B) >= 4 and leq(t, B))
    print(fn.split('/')[-1], f'n={n} HU0={hu(0)} HU1={hu(1)} a(bot)={gfp(bot)} S={sorted(S)} J={J} (top={top}) h(J)={hh(J)} p={p} h(p)={hh(p)} F(bot,p)={F[bot][p]} '
          f'u={u}: JFlat={F[bot][p] == bot} JoinPost0={leq(J, F[p][J])} PS2={p in R[2]} U2={u in R[2]} JS2={J in R[2]} JS3={J in R[3]} JA_p={leq(J, gfp(p))} '
          f'HTbelow_p={htp} top_in_R2={top in R[2]} chainJ={ch} ChainCross2={cc[2]} ChainCross1={cc[1]}')
