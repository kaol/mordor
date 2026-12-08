# Briefer: check frontier §7's s281 sentence (sink {2,5}, only fixed atom 4, frontier corners 11, 13 Cert1).
import sys, json
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
m = json.load(open(sys.argv[1])); m = m[0] if isinstance(m, list) else m
F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']; s = M(m['sets'], F)
print('fixed', [q for q in s.atoms if s.fixed(q)], 'cyc2', s.cyc2(), 'cols', s.cols, 'lam', {c: s.lam(c) for c in s.cols})
for c, d in s.cyc2():
    print('frontier', [(j, k, z, 'h', s.h[z], 'cert1', s.cert1(z), 'lam', s.lam(z)) for j, k, z in s.frontier(c, d)])
    print('fullfrontier', [(j, k, z, 'cert1', s.cert1(z)) for j, k, z in s.fullfrontier(c, d)])
