"""SAMPLES ONLY (a check of a by-hand argument, not evidence): for each simple directed cycle C of the edge graph on S
(c_0 -> c_1 -> ... -> c_0), m_i = c_{i-1} meet c_i, s = join of the m_i, T = least F(s,.)-prefixed point above every
line of C.  Hand claims: T = F(s,T) v s;  if some m_i <= F(s,T) then T <= F(s,T) (so T <= a(s));  in a distributive
lattice with not all m_i equal some m_i <= F(s,T)."""
import json, sys, hashlib, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json'))
seen = set(); stats = {}
def bump(k): stats[k] = stats.get(k, 0) + 1
def simple_cycles(nodes, adj, maxlen=12):
    out = []
    for st in nodes:
        stack = [(st, [st])]
        while stack:
            v, path = stack.pop()
            for w in adj[v]:
                if w == st and len(path) >= 2: out.append(path[:])
                elif w not in path and w > st and len(path) < maxlen: stack.append((w, path + [w]))
    return out
for p in paths:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    key = hashlib.md5(json.dumps([d['sets'], d['F'], sorted(d['S'])]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); L = M(d); le, F, h = L.le, L.F, L.h
    adj = {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}
    cyc = simple_cycles(sorted(L.S), adj)
    bump('models'); anyflat = False
    for C in cyc:
        bump('cycles')
        ms = [L.meet(C[i - 1], C[i]) for i in range(len(C))]
        s = L.bot
        for x in ms: s = L.join(s, x)
        lines = [L.lam(c) for c in C]
        J = L.bot
        for x in lines: J = L.join(J, x)
        pre = [z for z in range(L.n) if le[J][z] and le[F[s][z]][z]]
        T = next(z for z in pre if all(le[z][w] for w in pre))
        assert T == L.join(F[s][T], s), ('T != F(s,T) v s', p, C)
        some = any(le[x][F[s][T]] for x in ms)
        if some: assert le[T][F[s][T]]
        if len(set(ms)) > 1: assert some, ('distributive claim fails', p, C)
        bump('const atoms' if len(set(ms)) == 1 else 'nonconst')
        if some:
            bump('T<=a(s)')
            if L.flat(s): bump('s flat'); anyflat = True
            bump(f'h(s)={h[s]}')
    if anyflat: bump('models with a flat s_C')
print(stats)
