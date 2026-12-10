import sys, json
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
m = json.load(open(sys.argv[1]))[0]; L = ss.Lat(m['sets'])
for need in (set(K.GUARDS['EC4m']), set(K.GUARDS['EC4m']) | set(K.GUARDS['EC4'])):
    S, g, readF = K.encode(L, need, None, frozenset(['noCG']))
    print(sorted(need), S.solve(assumptions=[g[k] for k in K.GUARDS['EC4m']]))
