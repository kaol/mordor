"""Builds probes/sc.py from /home/user/mordor/experiments/amalgamation/direct356/cc2.py by anchored patches (each anchor
must match exactly once). Run once: python3 make_sc.py"""
import os
src = open('/home/user/mordor/experiments/amalgamation/direct356/cc2.py').read()
def patch(s, old, new):
    assert s.count(old) == 1, ('anchor count', s.count(old), old[:60])
    return s.replace(old, new)

DOC = '''"""Brief run 42 (sc.py = cc2.py + SIMPLE-CYCLE columns). Encoding of cc2 unchanged (one-hot F, down-set shadow U,
descents d, first landing LAND, rows = height-k q with a first landing z > q, edge c -> e iff e <= lam_c and
lam_e != lam_c; WORLD HTj = no x with h x <= j has F(x,y) <= x at h y >= k+2; 'none' = no world).
NEW: a simple cycle is encoded by positions p = 0..M-1 (M = min(#rows, 10)): P(p,q) one row per used position, used
positions a prefix of length >= 3, each row at most once, consecutive used positions joined by an edge, last used
position -> position 0 by an edge. In(q) = q sits on the cycle. meet = the lattice meet of the cycle's rows
(lb(t) = t <= every row on the cycle; meet(t) = lb(t) and no upper cover of t is lb).
Columns (SAT = a model in which ...):
  SCC   a simple cycle with NO common lower element of height k-1          SAT refutes SimpleCycleCover
  SCCm  mutant (refuted relative, NCCn of ex4): a closed set S (every member has a successor in S) with no common
        lower element of height k-1
  MC    a simple cycle with HT at its meet (F(meet, y) not <= meet for every y of height >= k+2)   SAT refutes MeetCycle
        (run with WORLD = none: the ONLY HT assumed is at the meet)
  MCm   mutant (closed-set relative): a closed set S with HT at the meet of S
  MC4   MC with cycle length >= 4 (the triangle case is Lean: noTriangleK_core)
Every SAT model is replayed by brute force: monotonicity, world, landings, edges, the cycle read off the model is
checked to be a simple directed cycle, and the column's property is recomputed from the lattice.
usage: python3 sc.py k COLS WORLD CORPUS... [part i n]"""
'''
s = src
s = patch(s, '"""§34.3z³⁵⁶ (direct round): cc2.py, a SECOND', DOC + '_OLD = """§34.3z³⁵⁶ (direct round): cc2.py, a SECOND')
s = patch(s, "print('k', k, 'cols', COLS, 'world', WORLD, 'corpus', rest, 'part', part, '| SAT of CC refutes CycCover; CY = a cycle exists', flush=True)",
          "print('k', k, 'cols', COLS, 'world', WORLD, 'corpus', rest, 'part', part, '| SAT of SCC refutes SimpleCycleCover; SAT of MC/MC4 refutes MeetCycle; SCCm/MCm = closed-set mutants', flush=True)")
NEW = '''    lows = [t for t in range(n) if h[t] == k - 1]
    HTv = lambda t: v('HTv', t)
    for t in range(n):
        for y in range(n):
            if h[y] >= k + 2:
                for w in range(n):
                    if le[w][t]: add([-HTv(t), -f(t, y, w)])
    def meet_ht(mem):
        # mem(q): literal 'row q belongs to the set'; HT at the meet of the set
        lb = lambda t: v('lb', col, t)
        for t in range(n):
            outs = [mem(q) for q in rowsk if not le[t][q]]
            iff_and(lb(t), [-o for o in outs])
            mt = v('mt', col, t); iff_and(mt, [lb(t)] + [-lb(t2) for t2 in L.covers_up[t]])
            add([-mt, HTv(t)])
    if col in ('SCC', 'MC', 'MC4'):
        M = min(len(rowsk), 10)
        Pp = lambda p, q: v('Pp', p, q); Us = lambda p: v('Us', p); In = lambda q: v('In', q)
        for p in range(M):
            add([-Us(p)] + [Pp(p, q) for q in rowsk])
            for q in rowsk:
                add([-Pp(p, q), Us(p)])
                for q2 in rowsk:
                    if q2 > q: add([-Pp(p, q), -Pp(p, q2)])
            if p + 1 < M: add([-Us(p + 1), Us(p)])
        for p in range(3 if col != 'MC4' else 4): add([Us(p)])
        for q in rowsk:
            iff_or(In(q), [Pp(p, q) for p in range(M)])
            for p in range(M):
                for p2 in range(p + 1, M): add([-Pp(p, q), -Pp(p2, q)])
        for p in range(M):
            for q in rowsk:
                for r in rowsk:
                    if r == q: continue
                    if p + 1 < M: add([-Pp(p, q), -Pp(p + 1, r), E(q, r)])
                    add([-Pp(p, q), -Pp(0, r)] + ([Us(p + 1)] if p + 1 < M else []) + [E(q, r)])
        if col == 'SCC':
            for t in lows: add([In(q) for q in rowsk if not le[t][q]])
        else: meet_ht(In)
    if col == 'SCCm':
        for t in lows: add([Sm(q) for q in rowsk if not le[t][q]])
    if col == 'MCm': meet_ht(Sm)
    if not S.solve(): return None
    m = set(l for l in S.get_model() if l > 0)
    F = [[next(w for w in range(n) if ids[('f', x, y, w)] in m) for y in range(n)] for x in range(n)]
    cyc = None
    if col in ('SCC', 'MC', 'MC4'):
        cyc = []
        for p in range(M):
            qs = [q for q in rowsk if ids.get(('Pp', p, q)) in m]
            if qs: cyc.append(qs[0])
    Sset = [q for q in rowsk if ids[('S', q)] in m]
    return F, cyc, Sset
'''
s = patch(s, '''    if not S.solve(): return None
    m = set(l for l in S.get_model() if l > 0)
    F = [[next(w for w in range(n) if ids[('f', x, y, w)] in m) for y in range(n)] for x in range(n)]
    return F
''', NEW)
REPLAY_OLD = '''    assert core(Xs), 'cycle'
    if col in ('CC', 'CCt'):'''
REPLAY_NEW = '''    assert core(Xs), 'cycle'
    lows = [t for t in range(n) if h[t] == k - 1]
    HTok = lambda t: not any(h[y] >= k + 2 and le[F[t][y]][t] for y in range(n))
    def meetof(V):
        lbs = [t for t in range(n) if all(le[t][q] for q in V)]
        return next(t for t in lbs if all(le[t2][t] for t2 in lbs))
    def simple_cycles(V, maxlen=10):
        out = []
        def dfs(st, path):
            for e in E[path[-1]]:
                if e not in V: continue
                if e == st and len(path) >= 3: out.append(list(path))
                elif e > st and e not in path and len(path) < maxlen: dfs(st, path + [e])
        for s0 in sorted(V): dfs(s0, [s0])
        return out
    if col in ('SCC', 'MC', 'MC4'):
        assert cyc and len(set(cyc)) == len(cyc) >= (4 if col == 'MC4' else 3), 'simple'
        assert all(cyc[(i + 1) % len(cyc)] in E[cyc[i]] for i in range(len(cyc))), 'cycle edges'
        if col == 'SCC': assert not any(all(le[t][q] for q in cyc) for t in lows), 'no common cover'
        else: assert HTok(meetof(cyc)), 'HT at meet'
    if col in ('SCCm', 'MCm'):
        assert Sset and all(any(e in Sset for e in E[c]) for c in Sset), 'closed S'
        if col == 'SCCm': assert not any(all(le[t][q] for q in Sset) for t in lows), 'S no common cover'
        else: assert HTok(meetof(Sset)), 'HT at meet of S'
    if col in ('CC', 'CCt'):'''
s = patch(s, REPLAY_OLD, REPLAY_NEW)
s = patch(s, 'def replay(L, F, col):', 'def replay(L, F, col, cyc=None, Sset=None):')
s = patch(s, '''        F = solve(L, col)
        if F is None: T[col, 'unsat'] += 1; line.append(f'{col}:unsat'); continue
        Xs, E = replay(L, F, col); T[col, 'SAT'] += 1; line.append(f'{col}:SAT(rows={Xs})')
        models.append(dict(col=col, idx=idx, sets=L.S, F=F, k=k))''',
'''        r = solve(L, col)
        if r is None: T[col, 'unsat'] += 1; line.append(f'{col}:unsat'); continue
        F, cyc, Sset = r
        Xs, E = replay(L, F, col, cyc, Sset); T[col, 'SAT'] += 1; line.append(f'{col}:SAT(rows={Xs} cyc={cyc})')
        models.append(dict(col=col, idx=idx, sets=L.S, F=F, k=k, cyc=cyc, S=Sset))''')
s = patch(s, "print(f'  #{idx} n={L.n} H={L.height} ' + ' '.join(line)",
          "print(f'  #{idx} n={L.n} H={L.height} w={max(sum(1 for z in range(L.n) if L.rank[z] == lv) for lv in range(L.height + 1))} ' + ' '.join(line)")
s = patch(s, "json.dump(models, open('cc2_' + '_'.join(COLS) + f'_{k}_{WORLD}_' + '_'.join(rest[:5])", "json.dump(models, open('sc_' + '_'.join(COLS) + f'_{k}_{WORLD}_' + '_'.join(__import__('os').path.basename(a) for a in rest[:5])")
s = patch(s, "        if col == 'CCt':\n", "        if col in ('CCt', 'MCp'):\n")
s = patch(s, "    if col == 'MCm': meet_ht(Sm)\n", "    if col in ('MCm', 'MCp'): meet_ht(Sm)\n")
s = patch(s, "    if col in ('SCCm', 'MCm'):\n        assert Sset and all(any(e in Sset for e in E[c]) for c in Sset), 'closed S'\n",
             "    if col in ('SCCm', 'MCm', 'MCp'):\n        assert Sset and all(any(e in Sset for e in E[c]) for c in Sset), 'closed S'\n        if col == 'MCp': assert all(any(c in E[p] for p in Sset) for c in Sset), 'pred in S'\n")
s = patch(s, "  MC4   MC with cycle length", "  MCp   mutant: closed S with successor AND predecessor in S (TightCycle.noClosedCycleK's form with the height of s\n        dropped), HT at the meet of S\n  MC4   MC with cycle length")
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sc.py'), 'w').write(s)
print('wrote sc.py')
