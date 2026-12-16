"""brief367 brute force, written from the statements (uses bf.py only, not the SAT testers).
For each model file (dict or list of dicts with sets, F, k) print, for every stored model:
  HU_{k-1}                      no x with h x <= k-1 and high y >= x (h y >= k+2) with F(x,y) <= x
  cycle                         the successor-core of the height-k rows q < lam_q is nonempty
  MaxDepth fails  (NCCd/CYd)    for some atom t the successor-core of the rows above t is nonempty
  CycleBridge fails (CBy)       the successor-core of the rows whose landing carries no height-k bridge is nonempty
  mutant fails (CBm)            the same with height-(k+1) bridges
  BridgeLand fails              a cycle exists and no height-k bridge lies below the landing of ANY row q < lam_q
Bank replay = run this on banked models (no search)."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief367/probes')
from bf import M


def core(m, V):
    V = set(V)
    while True:
        T = {c for c in V if any(e in V for e in m.E[c])}
        if T == V: return sorted(V)
        V = T


def report(m):
    k, h, le, F, top, n = m.k, m.h, m.le, m.F, m.top, m.n
    br = lambda hb: [r for r in range(n) if h[r] == hb and F[0][r] == 0 and F[r][top] == top]
    out = dict(HU=m.HU(k - 1), cycle=bool(m.core))
    atoms = [t for t in range(n) if h[t] == 1]
    out['MaxDepth_fails'] = [t for t in atoms if core(m, [q for q in m.rows if le[t][q]])]
    for name, hb in (('CycleBridge_fails', k), ('mutant_k+1_fails', k + 1)):
        B = br(hb)
        out[name] = core(m, [c for c in m.rows if not any(le[r][m.lam[c]] for r in B)])
    Bk = br(k)
    out['BridgeLand_fails'] = bool(m.core) and not any(le[r][m.lam[q]] for r in Bk for q in m.rows)
    meets = []
    for cy in [c for c in m.simple_cycles(limit=2000) if m.chordless(c)]:
        meets.append(m.meet(cy))
    out['chordless_meet_heights'] = sorted({h[x] for x in meets})
    return out


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        D = json.load(open(fn)); D = D if isinstance(D, list) else [D]
        for d in D:
            m = M(d['sets'], d['F'], d.get('k', 3))
            print(fn.split('/')[-1][:48], d.get('col', ''), report(m), flush=True)
