"""Brief run 44 bank replay (no search). For each stored model (sets, F, k) evaluate, by brute force:
  cyc   = the exit-up relation among ANY height-k rows q < lambda_q (lambda_q = first element of height <= k+1 on
          row q's descent from top) has a cycle (iterated out-degree pruning leaves a nonempty core)
  TK_j  = no x in R_j has F(x, y) <= x at a column y of height >= k+2   (j = 0..k)
  AH_j  = no x in R_j has h(a x) >= k+2
  topR  = least j with top in R_j
and the hypotheses of the candidates of brief run 44:
  StageC1      hyp TK_{k-1}                                   (candidate: no cycle)
  TopStage     hyp TK_{k-2} and top not in R_{k-1}            (candidate: no cycle)
  ATK          hyp TK_{k-2} and AH_{k-2}                      (mutant-type relative: R_{k-1} of height <= k+1)
A model refutes a candidate iff cyc holds and the candidate's hypothesis holds.
  python3 replay44.py FILE.json ..."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss

def evaluate(m):
    L = ss.Lat(m['sets']); F = m['F']; k = m['k']; n = L.n; le = L.le; h = L.rank; top = L.top
    for x in range(n):
        for y in range(n):
            for x2 in L.covers_up[x]: assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]]
    def a(x):
        v = top
        while F[x][v] != v: v = F[x][v]
        return v
    def b(y):
        v = 0
        while F[v][y] != v: v = F[v][y]
        return v
    A = [a(x) for x in range(n)]; B = [b(y) for y in range(n)]
    R = [{0}]
    for j in range(k + 2):
        D = R[-1]; gen = set(D) | {A[x] for x in D} | {y for y in range(n) if B[y] in D}
        R.append({w for w in range(n) if any(le[w][g] for g in gen)})
    def desc(g):
        out = [top]
        for _ in range(L.height + 2): out.append(F[g][out[-1]])
        return out
    def lam(q): return next((z for z in desc(q) if h[z] <= k + 1), top)
    on = [q for q in range(n) if h[q] == k and q != top]
    Xr = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
    def edge(c, e): return c != e and le[e][lam(c)] and lam(e) != lam(c)
    Sx = set(Xr)
    while True:
        T = {c for c in Sx if any(edge(c, e) for e in Sx)}
        if T == Sx: break
        Sx = T
    high = [y for y in range(n) if h[y] >= k + 2]
    TK = [not any(le[F[x][y]][x] for x in R[j] for y in high) for j in range(k + 1)]
    AH = [all(h[A[x]] <= k + 1 for x in R[j]) for j in range(k + 1)]
    topR = next((j for j in range(len(R)) if top in R[j]), None)
    mt = top
    for q in Sx: mt = L.meet[mt][q]
    d = dict(k=k, n=n, H=L.height, w=max(sum(1 for z in range(n) if h[z] == lv) for lv in range(L.height + 1)),
             cyc=bool(Sx), core=sorted(Sx), depth=(k - h[mt]) if Sx else None, TK=TK, AH=AH, topR=topR)
    d['StageC1_hyp'] = TK[k - 1]
    d['TopStage_hyp'] = (TK[k - 2] if k >= 2 else True) and (topR is None or topR > k - 1)
    d['ATK_hyp'] = (TK[k - 2] and AH[k - 2]) if k >= 2 else True
    return d

if __name__ == '__main__':
    for fn in sys.argv[1:]:
        M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
        for i, m in enumerate(Ms):
            if 'k' not in m or 'F' not in m: continue
            d = evaluate(m)
            ref = [c for c in ('StageC1', 'TopStage', 'ATK') if d['cyc'] and d[c + '_hyp']]
            print(fn.split('/')[-1], i, 'k', d['k'], 'n', d['n'], 'H', d['H'], 'w', d['w'], 'cyc', d['cyc'], 'depth', d['depth'],
                  'TK', ''.join('1' if t else '0' for t in d['TK']), 'AH', ''.join('1' if t else '0' for t in d['AH']),
                  'topR', d['topR'], 'REFUTES', ref, flush=True)
