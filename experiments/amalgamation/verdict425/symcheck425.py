"""§34.3z⁴²⁵ worker's independent check of brief425's symmetry reduction on 2^7 (pure combinatorics, no solver).
In 2^7 a row is a 2-subset, its line λ_c is the 3-set c ∪ succ(c) for its cycle successor, and the cycle condition is:
consecutive rows distinct, |c_i ∩ c_{i+1}| = 1, λ_{c_i} ≠ λ_{c_{i+1}}, rows pairwise distinct (simple).
Enumerate every such cycle of length N ≤ NMAX on 7 points and check it maps, by some permutation of the 7 points and a
rotation (either orientation NOT allowed: the successor direction is fixed), onto a cycle whose first rows are one of
the five cubes A5 A9 A20 A24 B'."""
import itertools, sys, json
P = range(7)
rows = [frozenset(c) for c in itertools.combinations(P, 2)]
cubes = {'A5': [{0,1},{1,2},{2,3},{0,2}], 'A9': [{0,1},{1,2},{2,3},{0,3}], 'A20': [{0,1},{1,2},{2,3},{2,4}],
         'A24': [{0,1},{1,2},{2,3},{3,4}], 'B': [{0,1},{1,2},{1,3}]}
cubes = {k: [frozenset(s) for s in v] for k, v in cubes.items()}
def ok_edge(c, d, e):  # c -> d -> e consecutive: line of c = c|d, line of d = d|e
    return len(c & d) == 1 and (c | d) != (d | e)
def matches(cyc):
    N = len(cyc)
    for r in range(N):
        rot = cyc[r:] + cyc[:r]
        for name, pre in cubes.items():
            if len(pre) > N: continue
            # is there a permutation pi with pi(rot[i]) = pre[i] for i < len(pre)?  build partial map by backtracking
            def bt(i, mp):
                if i == len(pre): return True
                a, b = tuple(rot[i])
                tgt = tuple(pre[i])
                for x, y in ((a, b), (b, a)):
                    for u, v in ((tgt[0], tgt[1]),):
                        m2 = dict(mp); okk = True
                        for s, t in ((x, u), (y, v)):
                            if s in m2 and m2[s] != t: okk = False; break
                            m2[s] = t
                        if okk and len(set(m2.values())) == len(m2) and bt(i + 1, m2): return True
                return False
            if bt(0, {}): return name
    return None
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
cnt = 0; bad = 0; byname = {}
def ext(path):
    global cnt, bad
    N = len(path)
    if N >= 3 and len(path[-1] & path[0]) == 1 and ok_edge(path[-2], path[-1], path[0]) and ok_edge(path[-1], path[0], path[1]):
        if path[0] == min(path, key=lambda s: sorted(s)):  # count each rotation class once (cheap dedup)
            cnt += 1; nm = matches(path)
            byname[nm] = byname.get(nm, 0) + 1
            if nm is None:
                bad += 1
                if bad < 5: print('UNCOVERED', [sorted(s) for s in path])
    if N == NMAX: return
    for d in rows:
        if d in path or len(path[-1] & d) != 1: continue
        if N >= 2 and not ok_edge(path[-2], path[-1], d): continue
        ext(path + [d])
# fix first row up to symmetry: any cycle has its min row somewhere; enumerate all starts (no symmetry used here)
for c0 in rows:
    ext([c0])
print('NMAX', NMAX, 'cycles (rotation classes)', cnt, 'uncovered', bad, 'by cube', byname)
