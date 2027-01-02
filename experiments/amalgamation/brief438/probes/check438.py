"""brief438 independent brute-force checker (written from the statements; shares no code with lib438 or the encoders).
Usage: python3 check438.py MODEL.json
MODEL: sets (bitmasks), F (n x n indices), k, S, sigma ({row: successor}).  Prints, for sigma:
  simple cycle / row-graph edges / J_C = top / HU0 / HU1 / XE (HT at sigma's edge atoms) /
  EG2  (some sigma-edge c -> e and y in R_2 with lam_c v lam_e <= a(y)) / EGflat (y in R_1) / CGStop (y in R_2, F(y,top) = top)
Definitions: x <= y iff sets[x] subset sets[y]; h = longest chain from bottom; a(x) = join of all w with w <= F(x,w);
R_0 = {bot}; R_{j+1} = down(R_j u {a(x)} u {y : F(x,y) <= x}) over x in R_j; lam_q = first element of height <= 3 on
top, F(q,top), F(q,F(q,top)), ...; row: h(q) = 2 and q < lam_q; edge b0 -> b1: b1 != b0, b1 <= lam_b0, lam_b1 != lam_b0."""
import json, sys

def main(path):
    m = json.load(open(path)); st = m['sets']; F = m['F']; n = len(st)
    le = lambda x, y: st[x] & st[y] == st[x]
    bot = [x for x in range(n) if all(le(x, y) for y in range(n))][0]
    top = [x for x in range(n) if all(le(y, x) for y in range(n))][0]
    h = {}
    for x in sorted(range(n), key=lambda x: bin(st[x]).count('1')):
        h[x] = max([h[y] + 1 for y in range(n) if y != x and le(y, x) and y in h] or [0])
    def join(xs):
        ub = [z for z in range(n) if all(le(x, z) for x in xs)]
        return [z for z in ub if all(le(z, w) for w in ub)][0]
    def a(x): return join([w for w in range(n) if le(w, F[x][w])])
    down = lambda X: {y for y in range(n) if any(le(y, x) for x in X)}
    R = [{bot}]
    for j in range(3):
        G = set(R[-1])
        for x in R[-1]:
            G.add(a(x)); G |= {y for y in range(n) if le(F[x][y], x)}
        R.append(down(G))
    def lam(q):
        x = top; seen = set()
        while h[x] > 3:
            if x in seen: return None
            seen.add(x); x = F[q][x]
        return x
    isrow = lambda q: h[q] == 2 and lam(q) is not None and le(q, lam(q)) and q != lam(q)
    edge = lambda b0, b1: b1 != b0 and isrow(b0) and isrow(b1) and le(b1, lam(b0)) and lam(b1) != lam(b0)
    sig = {int(k): v for k, v in m['sigma'].items()}
    c0 = min(sig); cyc = [c0]; c = sig[c0]
    while c != c0 and len(cyc) <= n: cyc.append(c); c = sig[c]
    simple = sorted(cyc) == sorted(sig) and len(set(cyc)) == len(cyc)
    edges = all(edge(c, e) for c, e in sig.items())
    J = join([lam(c) for c in sig])
    def meet(x, y):
        lb = [z for z in range(n) if le(z, x) and le(z, y)]
        return [z for z in lb if all(le(w, z) for w in lb)][0]
    HT = lambda s: all(not le(F[s][B], s) for B in range(n) if h[B] >= 4 and le(s, B))
    HU0 = HT(bot); HU1 = all(HT(s) for s in range(n) if h[s] <= 1)
    XE = all(HT(meet(c, e)) for c, e in sig.items())
    def eg(Rs):
        return [(c, e, y) for c, e in sig.items() for y in Rs if le(join([lam(c), lam(e)]), a(y))]
    EG2 = eg(R[2]); EGf = eg(R[1])
    CGStop = [y for y in R[2] if F[y][top] == top]
    u = F[bot][top]
    print(f'{path}: n={n} cycle={cyc} simple={simple} edges={edges} Jtop={J == top} HU0={HU0} HU1={HU1} XE={XE} '
          f'EG2={bool(EG2)} EGflat={bool(EGf)} CGStop={bool(CGStop)} u_in_R2={u in R[2]} |R1|={len(R[1])} |R2|={len(R[2])}')
    return dict(simple=simple, edges=edges, Jtop=J == top, HU0=HU0, HU1=HU1, XE=XE, EG2=bool(EG2), EGflat=bool(EGf),
                CGStop=bool(CGStop))

if __name__ == '__main__':
    for p in sys.argv[1:]: main(p)
