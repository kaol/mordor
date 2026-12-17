"""brief375 verify375.py — independent brute-force re-check of a SAT model of ej375 (written from the statements,
shares no code with ej375's clauses or its check_spec).
For a model (sets, F, k, spec) it recomputes: monotonicity of F; a (gfp by descent), b (lfp by ascent); the stages
R_0..R_{k+1}; every world flag in spec (same names as ej375.world_spec); the NCCr rows (height-k q != top with
q < lam_q, lam_q = first element of height <= k+1 on (F q)^i top); the greatest successor-closed set of the edge
relation (c -> e iff e != c, e <= lam_c, lam_e != lam_c); a chordless cycle inside it (shortest by BFS); its meet and
edge meets; the stage of top and the generator that puts top there (anat375.analyse).
  python3 verify375.py FILE.json [variant]
"""
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/separation')
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import separator_stages as ss
import anat375


def check(sets, F, k, spec):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top; bot = L.bot
    for x in range(n):
        for y in range(n):
            for x2 in range(n):
                if le[x][x2]: assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]]

    def fix_down(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v

    def fix_up(y):
        v = bot
        while F[v][y] != v: v = F[v][y]
        return v
    A = [fix_down(x) for x in range(n)]; B = [fix_up(y) for y in range(n)]
    R = [{bot}]
    for _ in range(k + 1):
        D = R[-1]; G = D | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in G)})
    hi = lambda y: h[y] >= k + 2
    res = {}
    fl = spec.split('+') if spec else []
    if 'W' in fl: fl = [f for f in fl if f != 'W'] + [f'TO{k + 1}', f'T{k + 1}_{k + 1}', 'NT', 'DF']
    for f in fl:
        if f[:2] == 'HU': ok = all(not le[F[s][y]][s] for s in range(n) if h[s] <= int(f[2:]) for y in range(n) if hi(y) and le[s][y])
        elif f[:2] == 'HT': ok = all(not le[F[s][y]][s] for s in range(n) if h[s] <= int(f[2:]) for y in range(n) if hi(y))
        elif f[:2] == 'TK': ok = all(not le[F[s][y]][s] for s in R[int(f[2:])] for y in range(n) if hi(y))
        elif f[:2] == 'AH': ok = all(h[A[x]] <= k + 1 for x in R[int(f[2:])])
        elif f[:2] == 'TO': ok = top not in R[int(f[2:])]
        elif f[:2] == 'TA': ok = all(F[r][top] != top for r in R[int(f[2:])])
        elif f[:3] == 'NBR': ok = not any(F[bot][r] == bot and F[r][top] == top and h[r] >= int(f[3:]) for r in range(n))
        elif f[:3] == 'NBE': ok = not any(F[bot][r] == bot and F[r][top] == top and h[r] == int(f[3:]) for r in range(n))
        elif f == 'NT': ok = any(h[z] > k for z in R[k])
        elif f == 'DF': ok = not any(h[r] >= i and le[r][F[r][r]] for i in range(1, k) for r in R[i])
        elif f[0] == 'T' and '_' in f:
            j, bd = (int(u) for u in f[1:].split('_')); ok = all(h[z] <= bd for z in R[j])
        else: raise SystemExit('flag ' + f)
        res[f] = ok

    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
    rows = [q for q in range(n) if h[q] == k and q != top and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    S = set(rows)
    while True:
        T = {c for c in S if any(e in S for e in E[c])}
        if T == S: break
        S = T
    cyc = None
    for s0 in sorted(S):          # shortest cycle through s0 inside S
        prev = {s0: None}; dq = collections.deque([s0]); found = None
        while dq and found is None:
            u = dq.popleft()
            for e in E[u]:
                if e not in S: continue
                if e == s0: found = u; break
                if e not in prev: prev[e] = u; dq.append(e)
        if found is not None:
            path = [found]
            while prev[path[-1]] is not None: path.append(prev[path[-1]])
            c = path[::-1]
            if cyc is None or len(c) < len(cyc): cyc = c
    info = None
    if cyc:
        m = len(cyc); t = cyc[0]
        for q in cyc: t = L.meet[t][q]
        info = dict(cycle=cyc, lam=[lam(q) for q in cyc], meet=t, hmeet=h[t],
                    em=[L.meet[cyc[i]][cyc[(i + 1) % m]] for i in range(m)],
                    chordless=not any(cyc[j] in E[cyc[i]] for i in range(m) for j in range(m) if j not in (i, (i + 1) % m)))
    return res, sorted(S), info


if __name__ == '__main__':
    M = json.load(open(sys.argv[1])); Ms = M if isinstance(M, list) else [M]
    want = sys.argv[2] if len(sys.argv) > 2 else None
    for m in Ms:
        if want and m.get('variant') != want: continue
        res, S, info = check(m['sets'], m['F'], m['k'], m.get('spec', ''))
        print(m.get('variant'), m.get('spec'), m.get('col'), 'flags', res, 'all flags hold:', all(res.values()))
        print('  successor-closed rows', S, 'shortest cycle', info)
        a = anat375.analyse(m['sets'], m['F'], m['k'])
        print('  st(top)', a['st_top'], 'top entry', a.get('top_entry'), 'Rsizes', a['Rsizes'])
        print('  flags(anat)', a['flags'], flush=True)
