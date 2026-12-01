"""Pick the smallest replayed model refuting a statement from stored dumps; save it to cex/ with its coordinates.
  python3 cexsave.py NAME COLUMN|percorner OUT.json DUMP.json [...]   (COLUMN: replay column the model must satisfy)"""
import sys, json
sys.path.insert(0, sys.path[0])
import rep
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import bank, tight_probe as tp
name, colm, out = sys.argv[1:4]; best = None
for f in sys.argv[4:]:
    d = json.load(open(f)); d = d if isinstance(d, list) else [d]
    for k, mf in enumerate(d):
        L = tp.ss.Lat(mf['sets']); F = mf['F']
        if colm == 'percorner': ok, info = rep.percorner_fails(L, F)
        else: ok, info = rep.replay(L, F, colm)
        if ok and (best is None or L.n < best[0]): best = (L.n, f, k, mf, info)
if best is None: print(name, 'no refuting model'); sys.exit()
n, f, k, mf, info = best; m = bank.M(mf['sets'], mf['F'])
rec = dict(sets=mf['sets'], F=mf['F'], statement=name, source=f'{f.split("/")[-1]}#{k}',
           coords=dict(L=m.n, H=m.L.height, width=bank.width(m.L), N=m.N, branch=m.branch, M2=len(m.M2)), info=str(info))
json.dump(rec, open(out, 'w')); print(name, 'saved', out, rec['coords'], rec['source'])
