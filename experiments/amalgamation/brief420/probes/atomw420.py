"""SAMPLES/REPLAY ONLY: is the D2/ARoute witness a join of edge atoms?
  W1: some internal edge e of S and a set A of S-edge atoms with m_e in A, y = join A flat, j_e <= a(y).
  W2: some path p->c->d in S, y = (p^c) v (c^d) flat (atoms distinct), j(p->c) <= a(y) or j(c->d) <= a(y).
  W0: some edge, y = m_e flat with j_e <= a(y) (expected false: 'meet atom itself' refuted).
  D2: some edge, some flat y with j_e <= a(y)."""
import json, sys, hashlib, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json')) + sys.argv[1:]
seen = set(); st = {}
def bump(k): st[k] = st.get(k, 0) + 1
for p in paths:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    key = hashlib.md5(json.dumps([d['sets'], d['F'], sorted(d['S'])]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); L = M(d); le = L.le
    E = L.internal_edges(); J = {e: L.join(L.lam(e[0]), L.lam(e[1])) for e in E}; m = {e: L.meet(*e) for e in E}
    atoms = sorted(set(m.values())); flat = [y for y in range(L.n) if L.flat(y)]
    A = {y: L.a(y) for y in range(L.n)}
    d2 = any(le[J[e]][A[y]] for e in E for y in flat)
    w0 = any(L.flat(m[e]) and le[J[e]][A[m[e]]] for e in E)
    w1 = False
    for r in range(1, len(atoms) + 1):
        for sub in itertools.combinations(atoms, r):
            y = L.bot
            for x in sub: y = L.join(y, x)
            if not L.flat(y): continue
            if any(m[e] in sub and le[J[e]][A[y]] for e in E): w1 = True; break
        if w1: break
    w2 = False
    for (pp, c) in E:
        for (c2, dd) in E:
            if c2 != c: continue
            y = L.join(m[(pp, c)], m[(c, dd)])
            if m[(pp, c)] != m[(c, dd)] and L.flat(y) and (le[J[(pp, c)]][A[y]] or le[J[(c, dd)]][A[y]]): w2 = True
    bump('models')
    for k, v in (('D2', d2), ('W0', w0), ('W1', w1), ('W2', w2)): bump(k + (' holds' if v else ' fails'))
    if d2 and not w1: print('  W1 fails, D2 holds:', p.split('/')[-1])
print(st)
