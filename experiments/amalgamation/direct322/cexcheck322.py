"""§322: independent replay of brief run 29's counterexamples, from the definitions in SelfWalk.lean / brief322.
node: colour c with c <= lambda(c) and lambda(c) in Z.  S(m): atoms q <= m with lambda(q) = m.
walk edge c => e: c, e nodes, e <= lambda(c), lambda(e) != lambda(c), no q in S(lambda(c)) below lambda(e), e = phi(X), X high.
witness at node c: a high-column colour t <= lambda(c), t not in S(lambda(c)), no S(lambda(c))-member below lambda(t).
SelfWit fails: some node has a witness but no witness that is a self-colour with lambda != lambda(c)."""
import json, sys, itertools
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
for fn in sys.argv[1:]:
    d = json.load(open(fn)); d = d[0] if isinstance(d, list) else d
    F = json.loads(d['F']) if isinstance(d['F'], str) else d['F']; L = tp.ss.Lat(d['sets']); n, le, h = L.n, L.le, L.rank
    phi = F[0]; Z = {y for y in range(n) if phi[y] == 0}
    def desc(x):
        s = [L.top]
        while F[x][s[-1]] not in s: s.append(F[x][s[-1]])
        return s
    def lam(x): return next((y for y in desc(x) if h[y] <= 2), None)
    atoms = [a for a in range(n) if h[a] == 1]; hi = [y for y in range(n) if h[y] > 2]
    cols = [a for a in atoms if a in Z and any(phi[w] == a for w in range(n))]
    hc = {t for t in atoms if any(phi[X] == t for X in hi)}
    K = {c: {e for e in cols if lam(c) is not None and le[e][lam(c)]} for c in cols}
    bad = [(c, e) for c, e in itertools.combinations(cols, 2) if not (K[c] & K[e])]
    kedgebad = [(c, e) for c, e in bad if e in K[c] or c in K[e]]
    fixed = [q for q in Z if h[q] == 1 and lam(q) is not None and lam(q) not in Z and phi[lam(q)] == q]
    nodes = [c for c in cols if lam(c) is not None and le[c][lam(c)] and lam(c) in Z]
    S = lambda m: [q for q in atoms if le[q][m] and lam(q) == m]
    def edge(c, e): return (e in nodes and le[e][lam(c)] and lam(e) != lam(c) and not any(le[q][lam(e)] for q in S(lam(c))) and e in hc)
    E = [(c, e) for c in nodes for e in nodes if c != e and edge(c, e)]
    walks2 = [(a, b, c) for (a, b) in E for (b2, c) in E if b2 == b]
    def wit(c): return [t for t in cols if t in hc and le[t][lam(c)] and t not in S(lam(c)) and not any(le[q][lam(t)] for q in S(lam(c)))]
    selfwit_fail = [c for c in nodes if wit(c) and not any(le[t][lam(t)] and lam(t) != lam(c) for t in wit(c))]
    stars_at_nodes = [c for c in nodes if not wit(c)]
    cg = all(any(e != c for e in K[c]) for c in cols)
    print(f"{fn.split('/')[-1]:22s} |L| {n} H {L.height}: CG {cg} fixed {fixed} K-edge-bad {kedgebad} nodes {nodes} edges {E} 2-walks {walks2[:3]} SelfWit-fails-at {selfwit_fail} star-nodes {stars_at_nodes} | {d.get('statement','')[:90]}")
