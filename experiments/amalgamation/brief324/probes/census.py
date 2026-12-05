r"""Brief run 30: ROOM CENSUS for WalkAcyclic (lattice structure only, no SAT, no F).

A directed cycle of the walk (walk_probe `CY`) of minimal length k >= 4 is a ROTATING POLYGON (normal form, brief.md §3):
atoms c_0..c_{k-1}, lines m_i = c_i v c_{i+1} of height 2, consecutive lines distinct, and no vertex c_j on a line m_i
for j not in {i, i+1} (a vertex on another line is a chord, which shortens the cycle).  So a lattice can host a walk
cycle ONLY IF it contains such a chordless polygon of lines.  This script counts, per lattice, the chordless line
polygons of length 4..KMAX (as vertex cycles up to rotation/reflection), and the longest chordless line path.
Prints per lattice: n, H, width (largest rank level), #polygons by length, longest path (edges = lines).
Usage: python3 census.py KMAX corpus... [maxn N]"""
import sys, itertools, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from planted_lat import lattices

def census(L, KMAX):
    n, le, h = L.n, L.le, L.rank
    atoms = [a for a in range(n) if h[a] == 1]
    line = {}
    for a, b in itertools.combinations(atoms, 2):
        j = L.join[a][b]
        if h[j] == 2: line[a, b] = line[b, a] = j
    adj = {a: [b for b in atoms if (a, b) in line] for a in atoms}
    on = lambda c, m: le[c][m]
    polys = {k: set() for k in range(4, KMAX + 1)}
    best = [0]
    def ok_ext(path, nxt):
        # new line m = path[-1] v nxt; must differ from previous line; chordless w.r.t. all vertices so far
        m = line[path[-1], nxt]
        if len(path) >= 2 and on(nxt, line[path[-2], path[-1]]): return False
        if any(on(c, m) for c in path[:-1]): return False
        if any(on(nxt, line[path[i], path[i + 1]]) for i in range(len(path) - 2)): return False
        return True
    def dfs(path):
        best[0] = max(best[0], len(path) - 1)
        k = len(path)
        if k >= 4 and (path[-1], path[0]) in line:
            m = line[path[-1], path[0]]
            if (not on(path[1], m) and not on(path[0], line[path[-2], path[-1]]) and not any(on(c, m) for c in path[1:-1])):
                cyc = tuple(path); r = min(range(k), key=lambda i: cyc[i]); c1 = cyc[r:] + cyc[:r]; c2 = (c1[0],) + tuple(reversed(c1[1:]))
                polys[k].add(min(c1, c2))
        if k >= max(KMAX, 8): return
        for b in adj[path[-1]]:
            if b not in path and ok_ext(path, b): dfs(path + [b])
    for a in atoms: dfs([a])
    width = max(sum(1 for j in range(n) if h[j] == r) for r in range(L.height + 1))
    return width, {k: len(v) for k, v in polys.items()}, best[0], len(set(line.values()))

if __name__ == '__main__':
    KMAX = int(sys.argv[1]); args = sys.argv[2:]; maxn = None
    if 'maxn' in args: i = args.index('maxn'); maxn = int(args[i + 1]); args = args[:i] + args[i + 2:]
    tot = 0; host = 0
    print(f'census KMAX={KMAX} corpus {args} maxn {maxn} | per lattice: chordless line polygons by length; longest chordless line path', flush=True)
    for idx, L in enumerate(x for x in lattices(args) if not (x.rank[x.top] < 3 or (maxn and x.n > maxn))):
        w, P, lp, nl = census(L, KMAX); tot += 1; host += any(P.values())
        print(f'  #{idx} n={L.n} H={L.height} width={w} lines={nl} polygons={P} longest_path={lp}', flush=True)
    print(f'TOTAL {args}: {host}/{tot} lattices contain a chordless line polygon of length 4..{KMAX}', flush=True)
