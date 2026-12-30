"""brief415 vrf415.py: second brute force, written from the statements with its own lattice code (no m415, lr415,
lm412, vrf4xx). Input: a model {sets, F, S}. Checks on the given F: monotone, rows of height 2 with lines of height 3,
every row has an S-successor, S closed, J != top, HU_0, HO (outputs at every F_t-prefixed T >= lam_p v lam_c at every
item). Then rebuilds F# from the S-descents and lists, for each item-step mode ('low': F#(t,T) <= T; 'z': z ^ F#(t,T)
<= T; 'none'), every element z with J !<= z in the LowReach class (start atoms of F#(bot,y) for all y <= J of height
>= 4; item step for T in [lam_p v lam_c, J]; descent step d_i(q) <= J, q <= z => d_{i+1}(q) <= z).
Also on the given F: b(J) as the join-limit of the chain bot, F(bot,J), ...; BJ = (J <= b(J)); the prefixed points x of
column J with J !<= x; JOut fails (c !<= F(t,J) v t at an item); HT at the edge-meet atoms (atoms <= p ^ c, p -> c an edge
inside S) at every B >= t of height >= 4 (HTF), HT at the trace atoms (atoms below a row of S; traceHT) and only at B <= J (HTJ); distributivity.
Stages: a = gfp of a row, b = lfp of a column, R_0 = {bot}, R_{k+1} = down(R_k u a(R_k) u b^-1(R_k)); J in R_2, R_3;
JoinPost0 (J <= F(F(bot,J),J)); the column-J chain and ChainCross_2; the edge joins lam_p v lam_c in R_2; JBridge / GfpBridge witnesses (flat y = F(bot,y) = bot with J <= F(y,J) / J <= a(y)); HU_1.
Usage: vrf415.py MODEL.json"""
import json, sys

def run(m):
    sets = m['sets']; F = m['F']; S = m['S']; n = len(sets)
    sub = lambda a, b: sets[a] & ~sets[b] == 0
    full = 0
    for x in sets: full |= x
    pos = {x: i for i, x in enumerate(sets)}
    top = pos[full]; bot = min(range(n), key=lambda i: bin(sets[i]).count('1'))
    def jn(a, b):
        r = full
        for k in range(n):
            if sub(a, k) and sub(b, k): r &= sets[k]
        return pos[r]
    def mt(a, b):
        lows = [k for k in range(n) if sub(k, a) and sub(k, b)]
        return max(lows, key=lambda k: bin(sets[k]).count('1'))
    ht = {}
    def h(x):
        if x not in ht: ht[x] = max([h(y) + 1 for y in range(n) if y != x and sub(y, x)], default=0)
        return ht[x]
    atoms = [a for a in range(n) if h(a) == 1]
    mono = all(sub(F[x][y], F[x2][y2]) for x in range(n) for x2 in range(n) if sub(x, x2) for y in range(n) for y2 in range(n) if sub(y, y2) and (x == x2 or y == y2))
    def desc(q):
        ws = [top]
        while h(ws[-1]) > 3: ws.append(F[q][ws[-1]])
        return ws
    lam = {q: desc(q)[-1] for q in S}
    shape = all(h(q) == 2 and h(lam[q]) == 3 and sub(q, lam[q]) for q in S)
    edge = lambda p, c: p != c and sub(c, lam[p]) and lam[c] != lam[p]
    succ = all(any(edge(q, e) for e in S) for q in S); closed = all(any(edge(p, q) for p in S) for q in S)
    J = bot
    for q in S: J = jn(J, lam[q])
    hu0 = all(F[bot][B] != bot for B in range(n) if h(B) >= 4)
    items = [(p, c, t) for p in S for c in S if edge(p, c) and not sub(lam[c], lam[p]) for t in atoms if sub(t, p) and sub(t, c)]
    ho_fail = [(p, c, t) for (p, c, t) in items if any(sub(jn(lam[p], lam[c]), T) and sub(F[t][T], T) and not sub(c, jn(F[t][T], t)) for T in range(n))]
    data = [(q, desc(q)[i], desc(q)[i + 1]) for q in S for i in range(len(desc(q)) - 1)]
    G = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            r = top
            for (q, d, v) in data:
                if sub(x, q) and sub(y, d): r = mt(r, v)
            G[x][y] = r
    ys = [y for y in range(n) if h(y) >= 4 and sub(y, J)]
    def member(z, mode):
        if not all(any(sub(a, z) and sub(a, G[bot][y]) for a in atoms) for y in ys): return False
        for (p, c, t) in items:
            if mode == 'none' or not sub(t, z) or sub(c, z): continue
            A = jn(lam[p], lam[c])
            for T in range(n):
                if sub(A, T) and sub(T, J):
                    g = G[t][T] if mode == 'low' else mt(z, G[t][T])
                    if sub(g, T): return False
        return all(not (sub(q, z) and sub(d, J)) or sub(v, z) for (q, d, v) in data)
    w = bot
    while True:
        w2 = F[w][J]
        if w2 == w: break
        w = w2
    bJ = w
    xs = [x for x in range(n) if sub(F[x][J], x) and not sub(J, x)]
    jout_fail = [(p, c, t) for (p, c, t) in items if not sub(c, jn(F[t][J], t))]
    eat = sorted({t for p in S for c in S if edge(p, c) for t in atoms if sub(t, p) and sub(t, c)})
    htf = [(t, B) for t in eat for B in range(n) if h(B) >= 4 and sub(t, B) and sub(F[t][B], t)]
    htj = [(t, B) for (t, B) in htf if sub(B, J)]
    tat = sorted({t for q in S for t in atoms if sub(t, q)})
    tht = [(t, B) for t in tat for B in range(n) if h(B) >= 4 and sub(t, B) and sub(F[t][B], t)]
    dist = all(mt(a, jn(b, c)) == jn(mt(a, b), mt(a, c)) for a in range(n) for b in range(n) for c in range(n))
    def gfp(x):
        w = top
        while F[x][w] != w: w = F[x][w]
        return w
    def lfp(y):
        w = bot
        while F[w][y] != w: w = F[w][y]
        return w
    aa = [gfp(x) for x in range(n)]; bb = [lfp(y) for y in range(n)]
    flat = [y for y in range(n) if F[bot][y] == bot]
    R = [{bot}]
    for _ in range(3):
        g = R[-1] | {aa[x] for x in R[-1]} | {y for y in range(n) if bb[y] in R[-1]}
        R.append({z for z in range(n) if any(sub(z, w) for w in g)})
    chn = [bot]
    while F[chn[-1]][J] != chn[-1]: chn.append(F[chn[-1]][J])
    ejs = [(p, c, jn(lam[p], lam[c]) in R[2]) for p in S for c in S if edge(p, c)]
    stages = dict(chain=chn, ChainCross2=all(w in R[2] or sub(J, w) for w in chn), EdgeJoin_in_R2=ejs, aBot=(aa[bot] == bot), bTop=(bb[top] == top), JinR2=(J in R[2]), JinR3=(J in R[3]), topinR2=(top in R[2]),
                  JoinPost0=sub(J, F[F[bot][J]][J]), JBridge=[y for y in flat if sub(J, F[y][J])], GfpBridge=[y for y in flat if sub(J, aa[y])],
                  HU1=all(not sub(F[t][B], t) for t in atoms for B in range(n) if h(B) >= 4 and sub(t, B)))
    extra = dict(**stages, bJ=bJ, BJ=sub(J, bJ), prefixed_x_not_above_J=xs, JOut_fail=jout_fail, HTF_fail=htf, HTJ_fail=htj, traceHT_fail=tht, distributive=dist)
    viol = {mode: [z for z in range(n) if not sub(J, z) and member(z, mode)] for mode in ('low', 'z', 'none')}
    return dict(n=n, mono=mono, shape=shape, succ=succ, closed=closed, J=J, Jtop=(J == top), HU0=hu0, HO_fail=ho_fail,
                LowReach_viol=viol['low'], JointReach_viol=viol['z'], mutant_viol=viol['none'], **extra)

if __name__ == '__main__':
    for f in sys.argv[1:]:
        d = json.load(open(f)); d = d[0] if isinstance(d, list) else d
        print(f.split('/')[-1], run(d), flush=True)
