"""§34.3z⁴⁰⁵ independent brute force (written from the statements, shares no code with brief405/bf405.py):
lattice from 'sets' bitmasks, heights, joins, a (gfp by descent from ⊤), b (lfp by ascent from ⊥), stages R_0..R_3,
landings, rows, edges, HU_0/HU_1, S successor-closed, J, p, u, the column-J chain; statements CrossStep_2 at a given x,
JBridge, JARoute, JoinStage2, ChainCross_2, TopJoin, RJ2 (a point outside R_2 not above J), RT2 (⊤ ∉ R_2)."""
import json, sys
def load(m):
    sets = m['sets']; F = m['F']; n = len(sets)
    le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
    h = [None] * n
    for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')):
        bl = [j for j in range(n) if le[j][i] and j != i]; h[i] = 0 if not bl else 1 + max(h[j] for j in bl)
    top = max(range(n), key=lambda i: h[i]); bot = min(range(n), key=lambda i: h[i])
    def join(x, y):
        ub = [z for z in range(n) if le[x][z] and le[y][z]]
        return next(z for z in ub if all(le[z][w] for w in ub))
    def a(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def b(y):
        w = bot
        while F[w][y] != w: w = F[w][y]
        return w
    R = [{w for w in range(n) if le[w][bot]}]
    for _ in range(3):
        gen = set(R[-1]) | {a(x) for x in R[-1]} | {y for y in range(n) if b(y) in R[-1]}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    def lam(q):
        w = top
        for _ in range(n + 1):
            if h[w] <= 3: return w
            w = F[q][w]
    rows = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    return dict(n=n, F=F, le=le, h=h, top=top, bot=bot, join=join, a=a, b=b, R=R, lam=lam, rows=rows, E=E)
def check(m, x=None):
    L = load(m); F, le, h, top, bot, R = L['F'], L['le'], L['h'], L['top'], L['bot'], L['R']; n = L['n']
    S = m.get('S') or []
    HU = lambda j: all(not le[F[s][B]][s] for s in range(n) if h[s] <= j for B in range(n) if h[B] >= 4 and le[s][B])
    okS = bool(S) and all(c in L['rows'] and any(e in S for e in L['E'][c]) for c in S)
    J = bot
    for c in S: J = L['join'](J, L['lam'](c))
    flat = [y for y in range(n) if F[bot][y] == bot]
    ch = [bot]
    while F[ch[-1]][J] != ch[-1]: ch.append(F[ch[-1]][J])
    out = dict(HU0=HU(0), HU1=HU(1), S_ok=okS, J=J, Jtop=J == top, p=F[bot][J], u=F[bot][top], chain=ch,
               aBot=L['a'](bot) == bot, bTop=L['b'](top) == top,
               JBridge=any(le[J][F[y][J]] for y in flat), JARoute=any(le[J][L['a'](y)] for y in flat),
               JoinStage2=J in R[2], JoinStage3=J in R[3], PStage2=F[bot][J] in R[2],
               JoinPost0=le[J][F[F[bot][J]][J]],
               ChainCross2=all(w in R[2] or le[J][w] for w in ch), TopIn2=top in R[2],
               RJ2=[w for w in range(n) if w not in R[2] and not le[J][w]], flatfull=[y for y in flat if F[y][top] == top])
    if x is not None:
        y = F[x][J]
        out['CrossStep_at_x'] = dict(x=x, x_in_R2=x in R[2], J_le_x=le[J][x], Fx=y, Fx_in_R2=y in R[2], J_le_Fx=le[J][y],
                                     fails=(x in R[2] and not le[J][x] and y not in R[2] and not le[J][y]))
    return out
if __name__ == '__main__':
    m = json.load(open(sys.argv[1])); m = m[0] if isinstance(m, list) else m
    x = int(sys.argv[2]) if len(sys.argv) > 2 else None
    r = check(m, x); r['RJ2'] = r['RJ2'][:10]; print(r)
