"""brief380 anat380.py (SAMPLES ONLY, design aid, never evidence): on banked k = 2 models with a cycle, per core edge
c -> e: J = λ_c ⊔ λ_e, h J, bridge below J, lines flat (F(⊥,λ) = ⊥) / full (F(λ,⊤) = ⊤), J full, φJ = F(⊥,J) ≤ J,
U = least F(⊥,-)-prefixed element above both lines, and global data: high elements full, minimal full points,
maximal flat points, the column-⊤ ascent, row ⊥ descent.
usage: python3 anat380.py [all]   (default: HU_1 models only)"""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict375'); import vrf375
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
B = '/home/user/mordor/experiments/amalgamation/bank/'
ALL = 'all' in sys.argv
def models():
    for ent in json.load(open(B + 'index.json')):
        m = json.load(open(B + ent['file']))
        ms = m if isinstance(m, list) else [m]
        for x in ms:
            if isinstance(x, dict) and 'F' in x and x.get('k') == 2: yield ent['file'], x
for fn, m in models():
    try: d = vrf375.run(m['sets'], m['F'], 2)
    except Exception: continue
    if d['shortest'] is None: continue
    if not ALL and not d['HU'][1]: continue
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= 3: return u
            u = F[x][u]
    phi = lambda y: F[0][y]
    flat = lambda r: F[0][r] == 0
    full = lambda r: F[r][top] == top
    br = [r for r in range(n) if flat(r) and full(r)]
    Xs = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in Xs if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in Xs}
    V = set(Xs)
    while True:
        T = {c for c in V if any(e in V for e in E[c])}
        if T == V: break
        V = T
    def U(z):  # least phi-prefixed above z
        cands = [x for x in range(n) if le[z][x] and le[phi(x)][x]]
        return min(cands, key=lambda x: h[x]) if all(le[cands[0]][y] or True for y in cands) else None
    def Uleast(z):
        cands = [x for x in range(n) if le[z][x] and le[phi(x)][x]]
        m0 = cands[0]
        for x in cands: m0 = mt[m0][x]
        return m0
    hi_full = all(full(x) for x in range(n) if h[x] >= 4)
    minfull = [r for r in range(n) if full(r) and not any(s != r and le[s][r] and full(s) for s in range(n))]
    maxflat = [r for r in range(n) if flat(r) and not any(s != r and le[r][s] and flat(s) for s in range(n))]
    asc = [0]
    while F[asc[-1]][top] != asc[-1] and len(asc) < n + 2: asc.append(F[asc[-1]][top])
    print(f'== {fn}  n={n} HU={d["HU"]} core={len(V)} short={d["shortest"]} bridges h={sorted(h[r] for r in br)}')
    print(f'   high all full={hi_full}  minfull h={sorted(h[r] for r in minfull)} (flat: {[flat(r) for r in minfull]})'
          f'  maxflat h={sorted(h[r] for r in maxflat)} (full: {[full(r) for r in maxflat]})  ascent h={[h[x] for x in asc]}')
    for c in sorted(V):
        for e in E[c]:
            if e not in V: continue
            lc, le_ = lam(c), lam(e); J = jn[lc][le_]
            u = Uleast(J)
            below3 = [z for z in range(n) if h[z] == 3 and le[z][J]]
            third = [z for z in below3 if z not in (lc, le_)]
            print(f'   {c:>2}->{e:<2} J={J:>2} hJ={h[J]} B≤J={int(any(le[r][J] for r in br))} '
                  f'lc flat/full={int(flat(lc))}{int(full(lc))} le flat/full={int(flat(le_))}{int(full(le_))} '
                  f'Jfull={int(full(J))} φJ≤J={int(le[phi(J)][J])} hφJ={h[phi(J)]} φJ≤e={int(le[phi(J)][e])} U=J:{int(u == J)} hU={h[u]} '
                  f'#3below={len(below3)} third(flat,full)={[(int(flat(z)), int(full(z))) for z in third][:6]}')
