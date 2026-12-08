# Briefer (samples only): in regime R1 2-cycles, the third atoms tau below J = c v d: fixed?, lam(tau), phi(lam(J)).
import sys, json
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
for f in sys.argv[1:]:
    Ms = json.load(open(f)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for m in Ms:
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; s = M(m['sets'], F)
        for c, d in s.cyc2():
            J = s.L.join[c][d]; lJ = s.lam(J)
            taus = [t for t in s.atoms if s.le[t][J] and t not in (c, d)]
            print(f[-45:], 'c,d', c, d, 'J', J, 'lam(J)', lJ, 'phi(lamJ)', s.phi[lJ] if lJ is not None else None,
                  'taus', [(t, 'col' if t in s.cols else '-', 'fixed' if s.fixed(t) else 'nofix', 'lam', s.lam(t)) for t in taus])
