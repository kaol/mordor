"""§324: definitional check of brief run 30's counterexamples.  A low element L is CLOSED when A <= phi(A) v L implies
A <= L for every A.  Report: ZT, the closed height-2 elements, and any cycle of distinct closed lines linked atom to atom
(each consecutive pair sharing a distinct atom), searched exhaustively over line sequences up to length 7."""
import json, sys, itertools
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import tight_probe as tp
for fn in sys.argv[1:]:
    d = json.load(open(fn)); d = d[0] if isinstance(d, list) else d
    F = json.loads(d['F']) if isinstance(d['F'], str) else d['F']; L = tp.ss.Lat(d['sets']); n, le, h = L.n, L.le, L.rank
    phi = F[0]; Z = [y for y in range(n) if phi[y] == 0]
    zt = all(h[y] <= 2 for y in Z)
    closed = [l for l in range(n) if h[l] == 2 and all(not le[A][L.join[phi[A]][l]] or le[A][l] for A in range(n))]
    atoms = lambda l: [a for a in range(n) if h[a] == 1 and le[a][l]]
    cyc = None
    for r in range(3, 8):
        for seq in itertools.permutations(closed, r):
            if seq[0] != min(seq): continue
            shared = [set(atoms(seq[i])) & set(atoms(seq[(i + 1) % r])) for i in range(r)]
            if all(shared):
                for pick in itertools.product(*[sorted(s) for s in shared]):
                    if len(set(pick)) == r: cyc = (seq, pick); break
            if cyc: break
        if cyc: break
    print(f"{fn.split('/')[-1]:24s} |L| {n} H {L.height}: ZT {zt} closed lines {closed} closed-line cycle {cyc} | {d.get('statement','')[:80]}")
