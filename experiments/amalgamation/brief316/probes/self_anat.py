"""Samples only (bank replay): self-colours in stored one-defect models (W0^(1) + NoFix).
  Zself  : colour c with c <= lambda(c) in Z      (PLS configuration; pls_W0 needs universality to refute it)
  Xself  : colour c with c <= lambda(c) not in Z  (exit self-colour; phi(lambda(c)) != c by NoFix)
  SelfAtDefect: every Z-self colour lands at the defect row."""
import sys, json, glob, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pin_check import profile, kdef, ss
A = '/home/user/mordor/experiments/amalgamation/'
BADONLY = "--bad" in sys.argv; args = [a for a in sys.argv[1:] if a != "--bad"]
files = sorted(set(sum((glob.glob(A + d + '/*.json') for d in args if not d.endswith('.json')), []))) + [a for a in args if a.endswith('.json')]
seen = set(); cnt = collections.Counter(); ex = []
for fn in files:
    try: Ms = json.load(open(fn))
    except Exception: continue
    Ms = Ms if isinstance(Ms, list) else [Ms]
    for i, mm in enumerate(Ms):
        if not isinstance(mm, dict) or 'sets' not in mm or 'F' not in mm: continue
        F = json.loads(mm['F']) if isinstance(mm['F'], str) else mm['F']
        key = (tuple(mm['sets']), json.dumps(F))
        if key in seen: continue
        seen.add(key)
        L = ss.Lat(mm['sets']); p = profile(mm['sets'], F, L)
        if kdef(p) != 1 or p['hint'] is None: continue
        m = p['TbDef'][0]; lam = p['lam']; Zs = {x for x in range(L.n) if F[0][x] == 0}
        zs = [c for c in p["selfc"] if lam[c] in Zs and (BADONLY is False or c in p["selfbad"])]; xs = [c for c in p['selfc'] if lam[c] not in Zs]
        ok = all(lam[c] == m for c in zs)
        cnt[('SelfAtDefect', ok)] += 1; cnt[('#Zself', len(zs))] += 1; cnt[('#Xself', len(xs))] += 1
        cnt[('Zself off defect, ClosedHint', p['closedHint'], 'count>0', any(lam[c] != m for c in zs))] += 1
        if not ok: ex.append((os.path.relpath(fn, A) if fn.startswith(A) else os.path.basename(fn), i, p['n'], p['H'], p['width'], m, [(c, lam[c]) for c in zs]))
for k_, v in sorted(cnt.items(), key=str): print(k_, v)
print('SelfAtDefect failures', len(ex)); [print('  ', r) for r in sorted(ex, key=lambda r: r[2])[:8]]
