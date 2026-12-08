# Briefer: replay stored models through ks_probe.check WITH drop flags (ks_probe's own replay mode passes no flags).
#   python3 replay_drop.py FILE.json COL[,COL...] [flags...]
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
import ks_probe as kp
f, cols = sys.argv[1], sys.argv[2].split(','); drop = frozenset(sys.argv[3:])
Ms = json.load(open(f)); Ms = Ms if isinstance(Ms, list) else [Ms]; cnt = collections.Counter()
for m in Ms:
    F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
    colv, info = kp.check(kp.ss.Lat(m['sets']), F, drop)
    print('  |L|', len(m['sets']), {c: colv[c] for c in cols}, 'nofix', info['nofix'])
    for c in cols: cnt[c, colv[c]] += 1
print('replay', f.split('/')[-1], sorted(drop), dict(cnt))
