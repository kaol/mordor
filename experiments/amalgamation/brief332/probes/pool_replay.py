# Briefer run 33 (SAMPLES ONLY): definitional replay of b33 columns over the stored W0 pool (check(), world drop noCG noUnb noPJ).
import sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import b33_probe as bp
pool = json.load(open(sys.argv[1])); cols = sys.argv[2].split(','); drop = frozenset(['noCG', 'noUnb', 'noPJ'])
cnt = collections.Counter(); bad = collections.defaultdict(list)
for i, r in enumerate(pool):
    colv, info = bp.check(bp.ss.Lat(r['sets']), r['F'], drop)
    for c in cols:
        cnt[c, colv[c]] += 1
        if colv[c]: bad[c].append(i)
for k in sorted(cnt): print(k, cnt[k])
json.dump(bad, open('pool_replay_hits.json', 'w'))
