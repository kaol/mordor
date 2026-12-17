"""brief370/probes/verify370.py — independent brute-force check of stored models (bf370.py, no tester code).

For each model (sets, F, k[, col]) it recomputes the exit-up nodes and the chordless cycles of the cycle core, and
evaluates, on CHORDLESS cycles C (the form the statements are made in, not the tester's successor-closed S):
  gap-2 bases t (h t = k-2, t below every row of C) and per C:
    HTt   HT-up at t (columns y >= t, h y >= k+2)
    trip  triples of C (x = c_i ⊓ c_{i+1} = c_{i+1} ⊓ c_{i+2}); HTtrip = HT-up at every triple >= t
    edge  edge meets of C; HTedge = HT-up at every edge meet >= t
  so  TripleGap fails on C iff HTt ∧ HTtrip;  EdgeGap fails iff HTt ∧ HTedge;  M1 iff HTt;  M2 iff HTedge.
  WideBot(3): HU_{k-1} (HT-up at every x with h x <= k-1, high band) ∧ HT-up at ⊥ over h y >= 3, and a cycle.
Also prints the meet height of each chordless cycle (depth calibration) and the flat columns over t of height k+1.
"""
import sys
from bf370 import load

def report(M, tag=''):
    k = M.k; n = M.n; h = M.h; le = M.le; F = M.F
    htu = lambda x, b0: not any(h[y] >= b0 and le[x][y] and le[F[x][y]][x] for y in range(n))
    C0 = M.core(M.nodes())
    HU = all(htu(x, k + 2) for x in range(n) if h[x] <= k - 1)
    out = dict(core=C0, HU=HU, WBband3=htu(M.bot, 3), WBband4=htu(M.bot, 4))
    rows = []
    for cyc in M.simple_cycles(C0, 10):
        m = len(cyc); mt = M.meet_of(cyc)
        em = [M.meet[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
        trip = sorted({em[i] for i in range(m) if em[i] == em[(i + 1) % m]})
        for t in range(n):
            if h[t] != k - 2 or not all(le[t][c] for c in cyc): continue
            HTt = htu(t, k + 2)
            HTtrip = all(htu(x, k + 2) for x in trip if le[t][x])
            HTedge = all(htu(x, k + 2) for x in em if le[t][x])
            flat = [B for B in range(n) if le[t][B] and h[B] == k + 1 and le[F[t][B]][t]]
            rows.append(dict(cyc=cyc, meet=mt, hmeet=h[mt], t=t, TG_fails=HTt and HTtrip, EG_fails=HTt and HTedge,
                             M1=HTt, M2=HTedge, triples=trip, edge_meets=em, flat_k1=flat))
    out['cycles'] = rows
    return out

if __name__ == '__main__':
    for fn in sys.argv[1:]:
        import json
        raw = json.load(open(fn)); raws = raw if isinstance(raw, list) else [raw]
        for i, (M, r) in enumerate(zip(load(fn), raws)):
            o = report(M)
            print(fn.split('/')[-1], i, 'col', r.get('col'), 'idx', r.get('idx'), 'k', M.k, 'n', M.n,
                  'core', o['core'], 'HU', o['HU'], 'bot band>=3', o['WBband3'], 'bot band>=4', o['WBband4'])
            for c in o['cycles']:
                print('   chordless', c['cyc'], 'meet', c['meet'], 'h', c['hmeet'], 'base', c['t'], 'TG fails', c['TG_fails'],
                      'EG fails', c['EG_fails'], 'HT@t', c['M1'], 'HT@edges', c['M2'], 'triples', c['triples'],
                      'flat(k+1) over t', len(c['flat_k1']))
