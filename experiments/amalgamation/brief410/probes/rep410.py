"""brief410 bank replay (samples of stored models; exact per model): for every stored k = 2 model that carries S, evaluate
HU_0, the HingeOut hypothesis HO (all F_t-prefixed T, as stated) and HO_U (only at the hinge top U), EdgeHT (HT at the
edge-meet atoms), trace HT, BJ, FlatCross, and distributivity / change edges."""
import json, sys, os
from lat410 import Model, load
B = '/home/user/mordor/experiments/amalgamation/bank/'
idx = json.load(open(B + 'index.json'))
rows = []
for e in idx:
    try: d = json.load(open(B + e['file']))
    except Exception: continue
    ms = d if isinstance(d, list) else [d]
    for i, m in enumerate(ms):
        if m.get('k') != 2 or not m.get('S'): continue
        M = Model(m)
        S = M.S
        if not M.S_ok(): rows.append((e['file'], i, 'S not ok')); continue
        ed = M.edges()
        edge_atoms = sorted({t for (p, c) in ed for t in M.atoms() if M.le[t][p] and M.le[t][c]})
        trace = sorted({t for t in M.atoms() if any(M.le[t][c] for c in S)})
        change = [(p, c) for (p, c) in ed if M.meet(p, c) == M.bot]
        r = dict(f=e['file'], i=i, n=M.n, HU0=M.HU0(), HO=M.HO_all(), HOU=M.HO_U(),
                 EdgeHT=all(M.HT(t) for t in edge_atoms), TraceHT=all(M.HT(t) for t in trace),
                 BJ=M.BJ(), FC=M.FlatCross(), J=M.J(), Jtop=M.J() == M.top, nchange=len(change))
        rows.append(r)
for r in rows:
    if isinstance(r, tuple): print(r); continue
    flag = []
    if r['HU0'] and r['HO'] and not r['BJ']: flag.append('HINGEOUT-BJ-FAILS')
    if r['HU0'] and r['EdgeHT'] and not r['BJ']: flag.append('EDGEBJ-FAILS')
    if r['HU0'] and r['TraceHT'] and not r['BJ']: flag.append('BJ-FAILS')
    if r['HO'] != r['HOU']: flag.append('HO!=HOU')
    print(r, ' '.join(flag))
