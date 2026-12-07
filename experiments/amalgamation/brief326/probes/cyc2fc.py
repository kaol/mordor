"""brief run 31 (samples only): for W0 models (NoFix dropped) with a 2-cycle of atom landings (colours c != d,
lambda(c) = d, lambda(d) = c): is some frontier element m of (c,d), m in Z, a Cert1 row (lambda(m) not in Z and
phi(lambda(m)) <= m)?  (TwoCycleFC)  Also: is some mu-fixed atom below a frontier element (FF)?"""
import sys, os, collections; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kan import analyse, load; from frfix import frontier; import bank
tot = collections.Counter(); seen = set()
for p in sys.argv[1:]:
    for k, m in enumerate(load(p)):
        if not isinstance(m, dict) or 'sets' not in m: continue
        key = str(m['sets']) + str(m['F'])
        if key in seen: continue
        seen.add(key)
        A = analyse(m['sets'], m['F']); le, lam, Z, phi, h = A['le'], A['lam'], A['Z'], A['phi'], A['h']
        if not bank.M(m['sets'], m['F']).w0 or A['nofix']: continue
        if any(lam[c] is None for c in A['cols']): continue
        for c in A['cols']:
            for d in A['cols']:
                if c < d and lam[c] == d and lam[d] == c:
                    fr, links = frontier(A, c, d); fixed = set(A['fixed'])
                    fc = [z for z in fr if z in Z and z != A['bot'] and lam[z] is not None and lam[z] not in Z and le[phi[lam[z]]][z]]
                    ff = any(le[q][z] for q in fixed for z in fr)
                    tot['2-cycles'] += 1; tot['FC'] += bool(fc); tot['FF'] += ff
                    print(os.path.basename(p), k, 'n', A['n'], 'cycle', (c, d), 'frontier', sorted(fr), 'links', sorted(links), 'Cert1 corners', fc, 'fixed', sorted(fixed), 'FF', ff)
print(dict(tot))
