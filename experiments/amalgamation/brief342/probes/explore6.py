# brief run 36, P3 samples (SAMPLES ONLY): lambda-chains of lines of Z above one atom c
# (m -> lambda(m) while lambda(m) is again a line of Z above c). Reports chain lengths and any cycle.
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from envlib import load, E
cnt = collections.Counter(); cyc = []
for k, (x, m) in enumerate(load(sys.argv[1])):
    if not m.w0: continue
    s = E(m)
    for c in s.atoms:
        if c not in s.Zs: continue
        ups = [l for l in s.lines if s.le[c][l]]
        for l in ups:
            seen = [l]; cur = l
            while True:
                nx = m.lam(cur)
                if nx is None or nx not in ups: break
                if nx in seen: cyc.append((k, c, seen + [nx])); break
                seen.append(nx); cur = nx
            cnt[len(seen)] += 1
print('chain length (number of lines of Z above c visited) :', dict(sorted(cnt.items())))
print('cycles:', len(cyc), cyc[:5])
