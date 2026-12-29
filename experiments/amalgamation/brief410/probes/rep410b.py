#!/usr/bin/env python3
"""brief410 rep410b.py: bank replay of the lead's statements (no search). For every stored k = 2 bank model with S,
HU_0 and S a cycle set: HO (all prefixed T), BJ, JOut (c <= F(t,J) v t at every hinge item), AllLow (every meet-atom
hinge top below J), PJ (F(bot,J) <= J), OAF (no one-atom closed sub-cycle), closed (every row has an S-predecessor),
source rows, and, at every column-J prefixed x with J !<= x: propagation (items with t <= x have c <= x), the dark core,
and N (rows not below x)."""
import json, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from lat410 import Model
from oa410 import closed_one_atom
from dark410 import dark_core, propagation
B = '/home/user/mordor/experiments/amalgamation/bank/'
idx = json.load(open(B + 'index.json'))
print('file | HO BJ JOut AllLow PJ OAF closed | sources | per x: (x, propagation, |dark core|, N)')
for e in idx:
    d = json.load(open(B + e['file'])); ms = d if isinstance(d, list) else [d]
    for m in ms:
        if m.get('k') != 2 or not m.get('S'): continue
        M = Model(m)
        if not M.S_ok() or not M.HU0(): continue
        J = M.J(); it = M.hinge_items(); F = M.F
        jout = all(M.le[c][M.join(F[t][J], t)] for (p, c, t, U) in it)
        low = all(M.le[U][J] for (p, c, t, U) in it)
        src = [c for c in M.S if not any(M.edge(q, c) for q in M.S)]
        xs = [(x, int(propagation(M, x)), len(dark_core(M, x)), [c for c in M.S if not M.le[c][x]])
              for x in M.prefixed_col(J) if not M.le[J][x]]
        print(e['file'][:40].ljust(40), '|', int(M.HO_all()), int(M.BJ()), int(jout), int(low), int(M.le[F[M.bot][J]][J]),
              int(not closed_one_atom(M, M.S)), int(not src), '|', src, '|', xs[:4])
