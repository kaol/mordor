"""brief417 bank417.py -- bank replay (no search) of the brief's candidates on every banked k = 2 model with a stored S.

For each bank file with k = 2, sets, F and S: lattice from the sets (subset order; lub/glb by search, so closure-system
lattices are handled too), heights by longest chain, a/b by Kleene, stages R_0..R_3, lines, edges.
Reports: HU_1?, S a cycle set?, R_3 tight?, and for the candidates
  FlatGfp   some y in R_1 has h(a(y)) >= 4
  FlatGfpJ  some y in R_1 with y <= J (J = join of the lines of S) has h(a(y)) >= 4
  DescJ     the last nonzero point y* of row bot's descent from J (F(bot, y*) = bot) has h(a(y*)) >= 4
A candidate FAILS on a model iff the model lies in its hypothesis world (HU_1 and S a cycle set) and the witness is absent.
Usage: python3 bank417.py BANKDIR
"""
import sys, json, os, glob
K = 2
def analyse(d):
    sets = d['sets']; F = d['F']; n = len(sets)
    le = [[(sets[a] | sets[b]) == sets[b] for b in range(n)] for a in range(n)]
    bot = next(a for a in range(n) if all(le[a][b] for b in range(n))); top = next(a for a in range(n) if all(le[b][a] for b in range(n)))
    def lub(a, b):
        ub = [c for c in range(n) if le[a][c] and le[b][c]]
        return next(c for c in ub if all(le[c][x] for x in ub))
    ht = {}
    def height(a):
        if a not in ht: ht[a] = max([height(b) + 1 for b in range(n) if le[b][a] and b != a], default=0)
        return ht[a]
    h = [height(a) for a in range(n)]
    def gfp(x):
        z = top
        while F[x][z] != z: z = F[x][z]
        return z
    def lfp(y):
        z = bot
        while F[z][y] != z: z = F[z][y]
        return z
    A = [gfp(x) for x in range(n)]; B = [lfp(y) for y in range(n)]
    R = [{bot}]
    for _ in range(3):
        D = R[-1]; gen = D | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    high = [z for z in range(n) if h[z] >= K + 2]
    hu1 = all(not le[F[s][Bc]][s] for s in range(n) if h[s] <= 1 for Bc in high if le[s][Bc])
    lam = {}
    for q in range(n):
        if h[q] != K: continue
        dd = top
        for _ in range(n + 1):
            if h[dd] <= K + 1: break
            dd = F[q][dd]
        if h[dd] <= K + 1 and le[q][dd] and dd != q: lam[q] = dd
    S = d.get('S') or []
    edge = lambda c, e: c in lam and e in lam and e != c and le[e][lam[c]] and lam[e] != lam[c]
    cyc = bool(S) and all(q in lam for q in S) and all(any(edge(c, e) for e in S) for c in S)
    if not cyc: return dict(hu1=hu1, cyc=False)
    J = S and lam[S[0]]
    for c in S: J = lub(J, lam[c])
    wit = [y for y in R[1] if h[A[y]] >= K + 2]
    witJ = [y for y in wit if le[y][J]]
    z = J; ys = None
    for _ in range(n + 1):
        if z == bot: break
        if F[bot][z] == bot: ys = z; break
        z = F[bot][z]
    return dict(hu1=hu1, cyc=True, tight3=max(h[z] for z in R[3]) <= 3, topR2=top in R[2], J=J, hJ=h[J],
                FlatGfp=bool(wit), FlatGfpJ=bool(witJ), DescJ=(ys is not None and h[A[ys]] >= K + 2), ystar=ys,
                aystar=(A[ys] if ys is not None else None), witJ=witJ[:6], aBot=A[bot], n=n)

if __name__ == '__main__':
    files = sorted(glob.glob(os.path.join(sys.argv[1], '*.json')))
    cnt = dict(models=0, inworld=0, FlatGfp=0, FlatGfpJ=0, DescJ=0)
    for fp in files:
        if fp.endswith('index.json'): continue
        try: d = json.load(open(fp))
        except Exception: continue
        if not isinstance(d, dict) or d.get('k') != K or 'F' not in d or 'sets' not in d or not d.get('S'): continue
        try: r = analyse(d)
        except Exception as ex:
            print('ERR', os.path.basename(fp), ex); continue
        cnt['models'] += 1
        if not r['cyc']:
            print(f"{os.path.basename(fp)}: S not a cycle set under the stored lines (skipped) hu1={r['hu1']}"); continue
        tag = 'HU1' if r['hu1'] else 'notHU1'
        if r['hu1']:
            cnt['inworld'] += 1
            for c in ('FlatGfp', 'FlatGfpJ', 'DescJ'): cnt[c] += (not r[c])
        print(f"{os.path.basename(fp)} n={r['n']} {tag} R3tight={r['tight3']} topR2={r['topR2']} a(bot)={r['aBot']} J={r['J']}(h{r['hJ']}) "
              f"FlatGfp={r['FlatGfp']} FlatGfpJ={r['FlatGfpJ']} witJ={r['witJ']} DescJ={r['DescJ']} y*={r['ystar']} a(y*)={r['aystar']}")
    print('SUMMARY models with stored S:', cnt['models'], ' in HU_1 world with a cycle set:', cnt['inworld'],
          ' failures: FlatGfp', cnt['FlatGfp'], 'FlatGfpJ', cnt['FlatGfpJ'], 'DescJ', cnt['DescJ'])
