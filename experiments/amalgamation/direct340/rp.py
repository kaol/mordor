import sys, json, glob
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
for f in sys.argv[2:]:
    Ms = json.load(open(f)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for m in Ms:
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        L = ss.Lat(m['sets']); colv, info = K.check(L, F, frozenset(['noCG']))
        print(f.split('/')[-1][:60], m.get('lattice'), L.n, {c: colv[c] for c in sys.argv[1].split(',')})
