"""brief370: depth calibration of the M3 mutant models (independent: bf370 + verify370.report only).
For each stored M3 model: does some CHORDLESS cycle with a gap-2 base t satisfy HT@t and HT at every NON-triple edge meet >= t
(the M3 hypothesis in chordless form)? Reported with the cycle's meet height (meet height = h t means depth 2).
Also checks TG does not fail on any chordless cycle (candidate failure count)."""
import sys, json
from bf370 import load
from verify370 import report
fn = sys.argv[1]; raws = json.load(open(fn))
tot = d2 = d1 = tgf = 0
for M, r in zip(load(fn), raws):
    if r.get('col') != 'M3': 
        continue
    tot += 1; o = report(M); h = M.h; n = M.n; le = M.le; F = M.F; k = M.k
    htu = lambda x, b0: not any(h[y] >= b0 and le[x][y] and le[F[x][y]][x] for y in range(n))
    hits = []
    for c in o['cycles']:
        if c['TG_fails']: tgf += 1
        if c['M1'] and all(htu(x, k + 2) for x in c['edge_meets'] if le[c['t']][x] and x not in c['triples']):
            hits.append((c['cyc'], c['hmeet'], c['triples'], [x for x in c['triples'] if not htu(x, k + 2)]))
    deep = [x for x in hits if x[1] == k - 2]
    if deep: d2 += 1
    elif hits: d1 += 1
    print('idx', r.get('idx'), 'n', M.n, 'M3-chordless hits', len(hits), 'depth-2 hits', deep[:2], 'shallow', [x for x in hits if x[1] != k - 2][:1])
print('M3 models', tot, '| with a depth-2 (meet = t) chordless witness', d2, '| shallow only', d1, '| chordless TG failures', tgf)
