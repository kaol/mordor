"""SAMPLES ONLY: in models where s_C (join of the meet atoms of a simple cycle C) is not flat, describe the flat
witnesses: is some flat y with high a(y) a join of a subset of the cycle's atoms? does F(bot, s_C) relate?"""
import json, sys, hashlib, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
from cyc420 import simple_cycles
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json'))
seen = set(); st = {}
def bump(k): st[k] = st.get(k, 0) + 1
for p in paths:
    d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
    key = hashlib.md5(json.dumps([d['sets'], d['F'], sorted(d['S'])]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); L = M(d); le, F, h = L.le, L.F, L.h
    adj = {c: [e for e in L.edges_from(c) if e in L.S] for c in L.S}
    cyc = simple_cycles(sorted(L.S), adj)
    flatW = [y for y in range(L.n) if L.flat(y) and h[L.a(y)] >= 4]
    for C in cyc:
        ms = [L.meet(C[i - 1], C[i]) for i in range(len(C))]
        atoms = sorted(set(ms))
        s = L.bot
        for x in ms: s = L.join(s, x)
        if L.flat(s): continue
        bump('nonflat s_C')
        subs = []
        for r in range(1, len(atoms) + 1):
            for sub in itertools.combinations(atoms, r):
                y = L.bot
                for x in sub: y = L.join(y, x)
                subs.append((sub, y))
        good = [(sub, y) for sub, y in subs if L.flat(y) and h[L.a(y)] >= 4]
        if good: bump('some flat atom-subset join with high gfp')
        flatsub = [(sub, y) for sub, y in subs if L.flat(y)]
        print(p.split('/')[-1][:40], 'C', C, 'atoms', atoms, 's', s, 'h', h[s], 'F(bot,s)', F[L.bot][s],
              'flat atoms', [x for x in atoms if L.flat(x)], 'good subsets', [g[0] for g in good][:4],
              'flatW minimal', [y for y in flatW if not any(le[z][y] and z != y for z in flatW)][:6])
print(st)
