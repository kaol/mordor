# Briefer: independent definitional check (mod.py, not ks_probe) of a stored 2-cycle model: world, B, regimes, Cert1.
import sys, json
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
for f in sys.argv[1:]:
    Ms = json.load(open(f)); Ms = Ms if isinstance(Ms, list) else [Ms]
    for m in Ms:
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        s = M(m['sets'], F); J = s.L.join; mt = s.L.meet
        print(f.split('/')[-1], '|L|', s.n, 'H', s.h[s.top], 'mono', s.monotone(), 'W0', s.W0(), 'nofix', s.nofix())
        for c, d in s.cyc2():
            U = s.desc(c)[s.lidx(c)-1]; V = s.desc(d)[s.lidx(d)-1]; B = mt[U][V]; j = J[c][d]
            print('  cyc', c, d, 'i', s.lidx(c), s.lidx(d), 'B', B, 'hB', s.h[B], 'B in Z', B in s.Zs, 'lam(B)', s.lam(B),
                  'cert1(B)', s.cert1(B), 'R1', s.le[j][B], 'J', j, 'hJ', s.h[j], 'cert1(J)', s.cert1(j),
                  'phi(U)', s.phi[U], 'phi(V)', s.phi[V], 'fixedB', s.fixed(B))
