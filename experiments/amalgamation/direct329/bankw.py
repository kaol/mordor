# §329 worker: replay the BW*/STW* columns (ks_probe.check, world W0 without NoFix, drops noCG noUnb noPJ) over the bank.
import json, sys, glob, collections
sys.path.insert(0, '..'); import ks_probe as kp; ss = kp.ss
idx = json.load(open('../bank/index.json')); tot = collections.Counter(); hits = collections.defaultdict(list)
for e in idx:
    ms = json.load(open('../bank/' + e['file'])); ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
        if 'sets' not in m or 'F' not in m: continue
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        col, info = kp.check(ss.Lat(m['sets']), F, frozenset({'noCG', 'noUnb', 'noPJ'}))
        for c in ('BWv', 'BW1', 'BW2', 'BW', 'BWa', 'STWv', 'STW', 'STWf'):
            if col[c]: tot[c] += 1; hits[c].append(e['file'])
        tot['models'] += 1
print(dict(tot)); print({c: v for c, v in hits.items() if c in ('BWv', 'BW', 'BWa', 'STWv', 'STW')})
