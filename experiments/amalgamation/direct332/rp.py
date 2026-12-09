import sys, json, ks_probe as kp
D = frozenset(['noCG', 'noPJ', 'noUnb'])
for f in sys.argv[1:]:
    Ms = json.load(open(f)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for m in Ms:
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        c, info = kp.check(kp.ss.Lat(m['sets']), F, D)
        print(f.split('/')[-1][:60], len(m['sets']), {k: c[k] for k in ('AAS', 'AAm', 'AASl', 'AASA', 'NLS', 'NLSm', 'ADN', 'ADM', 'NAC', 'BWv', 'STWv')})
