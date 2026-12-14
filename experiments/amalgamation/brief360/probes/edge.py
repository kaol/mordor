"""brief run 43, edge.py — which lower elements' HT kills chordless first-landing cycles (per-configuration, exact).
Built on direct359/abs3.py (solve2 / replay2 imported unchanged: F : L x L -> L one-hot with down-set shadow, monotone
on true covers of both arguments; line lam_i = c_i v c_{i+1} closed for F(x, .) for EVERY x <= c_i (land_capture_row),
F(c_i, lam_i) <= lam_i, lam_i the FIRST landing of row c_i (descent from top, earlier points of height > k+1);
HT at t: F(t, B) not <= t for every B of height >= k+2).
Configurations: chordless cycles c_0..c_{m-1} (m >= 4) of height-k points with lines of height k+1 (geometric chordless:
c_j not <= lam_i for j not in {i, i+1}), meet s of height <= k-2 (the OPEN case: meet of height k-1 is noCycleK_cover),
kept only if the single-map abstraction (one phi, HT at the meet) is SAT (else the configuration is already closed).
Columns (each SAT = a cycle survives with HT on that set, i.e. a counterexample to the column's statement):
  M    HT at the meet only                     (mutant = MCcK, the nearest refuted relative; expected SAT)
  E    HT at every EDGE MEET e_i = c_i ^ c_{i+1} only (lead EdgeMCc; meet NOT included unless it is an edge meet)
  Em   HT at every edge meet and at the meet
  LH1  HT at every element of height <= k-1 below some row (control = LMCcK restricted, known UNSAT at k = 2)
  I    HT at the meet and at every ITERATED edge meet (E^1 = edge meets, E^{j+1} = meets of consecutive distinct
       entries of E^j): lead IterEdgeMCc (= Em when all edge meets have height k-1 >= 1 and k = 2)
  LHd  HT at every element below some row, rows included (= Lean LMCcK on this configuration)
  G1   HT at EVERY element of height <= k-1 (global HT_{k-1}, the §354 HTPoly_k world);  Gk: every element of height <= k
  NOTE (run 5 bug, fixed here): in run 5 these two columns were named LH2 / G2 and, by the suffix rule below, ran
  WITHOUT the first-landing clause; LH1, G1, I in run 5 had it.
  M2, Em2  M, Em WITHOUT the first-landing clause (AbsMCc2 level: closure + prefixed + HT only; no descents)
usage: python3 edge.py k MAXM TIMECAP CORPUS... [part i n] [cols M,E,Em,LH1]"""
import sys, json, time, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct359')
from pysat.solvers import Cadical153
from tight_probe import lattices
from abs3 import solve2, replay2
argv = sys.argv[1:]; k = int(argv[0]); MAXM = int(argv[1]); CAP = float(argv[2]); rest = argv[3:]
part = None; COLS = ['M', 'E', 'Em', 'LH1']; MEETMAX = k - 2
if 'meet0' in rest: rest.remove('meet0'); MEETMAX = 0
if 'part' in rest:
    j = rest.index('part'); part = (int(rest[j + 1]), int(rest[j + 2])); rest = rest[:j] + rest[j + 3:]
if 'cols' in rest:
    j = rest.index('cols'); COLS = rest[j + 1].split(','); rest = rest[:j] + rest[j + 2:]
print('meet height <=', MEETMAX, 'k', k, 'maxm', MAXM, 'corpus', rest, 'part', part, 'cols', COLS, flush=True)
print('SAT in a column = a chordless first-landing cycle (m>=4, meet height <= k-2) with lines closed, F monotone, '
      'HT on that column\'s set: a COUNTEREXAMPLE to the column\'s statement. M = mutant (MCcK).', flush=True)

def cycles(L):                      # copied from direct359/absmcc.py (k as a parameter)
    n = L.n; le = L.le; h = L.rank; jn = L.join
    P = [p for p in range(n) if h[p] == k]
    adj = {p: [q for q in P if q != p and h[jn[p][q]] == k + 1] for p in P}
    out = []
    def chordless(cyc):
        m = len(cyc)
        for i in range(m):
            lam = jn[cyc[i]][cyc[(i + 1) % m]]
            for j in range(m):
                if j not in (i, (i + 1) % m) and le[cyc[j]][lam]: return False
        return True
    def dfs(path):
        if len(path) >= 3 and path[0] in adj[path[-1]] and path[1] < path[-1] and chordless(path): out.append(list(path))
        if len(path) == MAXM: return
        for q in adj[path[-1]]:
            if q > path[0] and q not in path:
                ok = all(not le[q][jn[path[i]][path[i + 1]]] for i in range(len(path) - 1))
                if ok: dfs(path + [q])
    for p in P: dfs([p])
    return out

def solve1(L, lines, s):            # single-map abstraction (direct359/absmcc.py solve, k as a parameter)
    n = L.n; le = L.le; h = L.rank; jn = L.join
    ids = {}; S = Cadical153(); add = S.add_clause
    def v(*key):
        if key not in ids: ids[key] = len(ids) + 1
        return ids[key]
    g = lambda A, w: v('g', A, w); U = lambda A, u: v('U', A, u)
    for A in range(n):
        add([g(A, w) for w in range(n)])
        for w in range(n):
            for w2 in range(w + 1, n): add([-g(A, w), -g(A, w2)])
        for u in range(n):
            ls = [g(A, w) for w in range(n) if le[u][w]]
            add([-U(A, u)] + ls); [add([U(A, u), -l]) for l in ls]
    for A in range(n):
        for A2 in L.covers_up[A]:
            for u in range(n): add([-U(A, u), U(A2, u)])
    for lam in lines:
        for w in range(n):
            if not le[w][lam]: add([-g(lam, w)])
        for A in range(n):
            if le[A][lam]: continue
            for w in range(n):
                if le[A][jn[w][lam]]: add([-g(A, w)])
    for B in range(n):
        if h[B] >= k + 2:
            for w in range(n):
                if le[w][s]: add([-g(B, w)])
    r = S.solve(); S.delete(); return r

def iter_edges(L, cyc, s):          # meet + E^1 + E^2 + ... (E^{j+1} = meets of consecutive DISTINCT entries of E^j)
    D = {s}; seq = list(cyc)
    while True:
        m = len(seq); E = [L.meet[seq[i]][seq[(i + 1) % m]] for i in range(m)]
        D |= set(E); P = []
        for x in E:
            if not P or P[-1] != x: P.append(x)
        while len(P) > 1 and P[0] == P[-1]: P.pop()
        if len(P) <= 1 or P == seq: return sorted(D)
        seq = P

T = collections.Counter(); out = []; t0 = time.time()
for idx, L in enumerate(lattices(rest)):
    if part and idx % part[1] != part[0]: continue
    if L.height < k + 3: continue
    nopen = 0
    for cyc in cycles(L):
        m = len(cyc); s = cyc[0]
        for q in cyc: s = L.meet[s][q]
        if m < 4 or L.rank[s] > MEETMAX: continue
        lines = [L.join[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
        if not solve1(L, lines, s): T['closed1'] += 1; continue
        T['open'] += 1; nopen += 1
        edges = sorted({L.meet[cyc[i]][cyc[(i + 1) % m]] for i in range(m)})
        below = [t for t in range(L.n) if any(L.le[t][q] for q in cyc)]
        sets = {'M': [s], 'E': edges, 'Em': sorted(set(edges) | {s}), 'LH1': [t for t in below if L.rank[t] <= k - 1]}
        sets['M2'] = sets['M']; sets['Em2'] = sets['Em']
        sets['I'] = iter_edges(L, cyc, s)
        sets['LHd'] = below                                                   # LMCcK exactly (rows included)
        sets['G1'] = [t for t in range(L.n) if L.rank[t] <= k - 1]           # global HT_{k-1} (HTPoly_k, §354)
        sets['Gk'] = [t for t in range(L.n) if L.rank[t] <= k]               # global HT_k
        res = {}
        for col in COLS:
            first = col not in ('M2', 'Em2')
            F = solve2(L, k, cyc, lines, s, first, sets[col])
            if F is None: T[col, 'unsat'] += 1; res[col] = 'unsat'
            else:
                replay2(L, k, F, cyc, lines, s, first, sets[col]); T[col, 'SAT'] += 1; res[col] = 'SAT'
                out.append(dict(col=col, args=rest, idx=idx, sets=L.S, F=F, cycle=cyc, lines=lines, s=s, k=k,
                                edges=edges, HTset=sets[col]))
            if col in ('M', 'M2', 'LH1') and F is None: break          # mutant unsat: configuration silent for this run
        print(f'  #{idx} n={L.n} H={L.height} cyc={cyc} meet_h={L.rank[s]} edges_h={[L.rank[e] for e in edges]} {res} '
              f'{time.time() - t0:.0f}s', flush=True)
    print(f' lattice #{idx} n={L.n} H={L.height} open={nopen} totals={dict(T)} {time.time() - t0:.0f}s', flush=True)
    if time.time() - t0 > CAP: print('TIMECAP', flush=True); break
print('TOTAL', dict(T), flush=True)
json.dump(out, open('edge_' + '_'.join(COLS) + f'_{k}_' + '_'.join(rest[:5]) + (f'_p{part[0]}' if part else '') + '.json', 'w'))
