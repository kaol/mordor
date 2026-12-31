"""SAMPLES ONLY: for HU_1 models whose S is one simple cycle, where does a y in R_2 with J_C <= a(y) come from?
  aroute: some flat z with J_C <= a(a(z));  broute: some y with b(y) flat (F(x,y) <= x for a flat x) and J_C <= a(y);
  atom: some edge atom m_i (flat) with J_C <= a(a(m_i));  zsc: some flat z <= s_C with J_C <= a(a(z));
  zatom: some flat ATOM z with J_C <= a(a(z));  aasc: J_C <= a(a(z)) for z = some flat point below an edge row."""
import json, sys, glob, itertools, collections
sys.path.insert(0, '.')
from vrf405 import load
st = collections.Counter(); tot = 0
for p in sys.argv[1:]:
    try:
        m = json.load(open(p)); m = m[0] if isinstance(m, list) else m
        if m.get('k', 2) != 2 or 'F' not in m or not m.get('S') or len(m['S']) > 10: continue
        L = load(m)
    except Exception: continue
    F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    S, sets = m['S'], m['sets']
    if not all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if h[B] >= 4 and le[s][B]): continue
    cyc = None
    for perm in itertools.permutations(S[1:]):
        o = [S[0]] + list(perm)
        if all(o[(i + 1) % len(o)] in L['E'][o[i]] for i in range(len(o))): cyc = o; break
    if cyc is None: continue
    meet = lambda x, y: next(z for z in range(n) if sets[z] == (sets[x] & sets[y]))
    atoms = [meet(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))]
    sC = bot
    for t in atoms: sC = jn(sC, t)
    JC = bot
    for c in cyc: JC = jn(JC, lam(c))
    tot += 1
    flat = R[1]
    U = lambda y: le[JC][a(y)]
    A = [z for z in flat if U(a(z))]
    st['CGS'] += any(U(y) for y in R[2])
    st['aroute'] += bool(A)
    st['broute'] += any(U(y) for y in range(n) if any(le[F[x][y]][x] for x in flat))
    st['atom m_i'] += any(z in atoms for z in A)
    st['flat z <= s_C'] += any(le[z][sC] for z in A)
    st['flat atom z'] += any(h[z] == 1 for z in A)
    st['flat z below a cycle row'] += any(any(le[z][c] for c in cyc) for z in A)
    st['all edge atoms flat'] += all(t in flat for t in atoms)
    st['s_C flat'] += sC in flat
    st['every atom below a cycle row flat'] += all(t in flat for t in range(n) if h[t] == 1 and any(le[t][c] for c in cyc))
    st['every cycle row flat'] += all(c in flat for c in cyc)
    st['some cycle row flat'] += any(c in flat for c in cyc)
    st['witness z = a flat cycle row'] += any(c in A for c in cyc)
    st['witness z = flat point below a flat cycle row'] += any(le[z][c] and c in flat for z in A for c in cyc)
    st['J_C <= a(y) with y <= a(c) for a flat cycle row c'] += any(U(a(c)) for c in cyc if c in flat)
    st['witness z with a(z) >= some cycle row'] += any(le[c][a(z)] for z in A for c in cyc)
    st['witness z with a(z) >= every edge atom'] += any(all(le[t][a(z)] for t in atoms) for z in A)
    st['y = a(z) with z flat and a(z) >= s_C'] += any(le[sC][a(z)] for z in A)
print('simple-cycle HU_1 models', tot)
for k, v in sorted(st.items()): print(v, k)
