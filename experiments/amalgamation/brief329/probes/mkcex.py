# Briefer: write cex/*.json after re-checking each model definitionally with mod.py (monotonicity included).
import sys, json
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
R = '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/runs/'
C = '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/cex/'
def ld(f):
    Ms = json.load(open(f)); return Ms if isinstance(Ms, list) else [Ms]
def FF(m): return json.loads(m['F']) if isinstance(m['F'], str) else m['F']
def Bof(s, c, d): return s.L.meet[s.desc(c)[s.lidx(c)-1]][s.desc(d)[s.lidx(d)-1]]
def coords(s, c, d):
    return {'H': s.h[s.top], 'n': s.n, 'width_max_rank': max(sum(1 for x in range(s.n) if s.h[x] == r) for r in range(s.h[s.top]+1)),
            'landing_index': [s.lidx(c), s.lidx(d)], 'cycle': [c, d]}
out = []
# 1. TCJ2 at H10 (W0, NoFix and CG dropped)
m = ld(R + 'ks_TCJ2_lpath_10_4_5_6_6_cyc2_noCG_maxn40.json')[0]; s = M(m['sets'], FF(m))
assert s.monotone() and s.W0() and (3, 4) in s.cyc2()
J = s.L.join[3][4]; assert not s.cert1(J) and s.cert1(Bof(s, 3, 4))
out.append(('tcj2_lpath_h10.json', m, s, 3, 4,
  'TCJ2 (W0, NoFix and CG dropped): for every 2-cycle c,d of atom landings the join c v d is a Cert1 row. FAILS: join %d (height %d) is not Cert1; B = %d is Cert1 (BCert holds).' % (J, s.h[J], Bof(s, 3, 4)),
  'lpath 10 4 5 6 6 maxn 40 lattice #1 (exact ks_probe run r3)'))
# 2. STCm at width (W0, CG dropped)
m = ld(R + 'ks_STCm_planted_8_7_11_8_3_noCG_maxn40.json')[0]; s = M(m['sets'], FF(m))
assert s.monotone() and s.W0() and (4, 7) in s.cyc2()
out.append(('stcm_width_h8.json', m, s, 4, 7,
  'STCm (W0, NoFix and CG dropped): every nonempty forward-closed colour set with no mu-fixed member is a union of 2-cycles of atom landings. FAILS: S = {4,5,7}, lam(5) = 7 (5 is off the cycle 4<->7); STC holds (S contains the cycle).',
  'planted 8 7 11 8 3 maxn 40 lattice #1 (exact ks_probe run r4)'))
# 3. BCertW: W ^ NoFix stored model
src = 'direct309/uc_JD_planted_8_4_7_10_4_p0.json'
cm = [r for r in ld(R + 'cyc_models.json') if r['src'].endswith(src)]
for r in cm:
    s = M(r['sets'], r['F'])
    if not (s.base() and s.Wb() and s.nofix() and (1, 3) in s.cyc2()): continue
    B = Bof(s, 1, 3); lb = s.lam(B)
    ok = s.le[lb][B] or (lb in s.PJ and s.le[s.lam(lb)][lb]) or s.cert1(B)
    if ok or not s.monotone(): continue
    out.append(('bcertw_w_nofix_h8.json', {'sets': r['sets'], 'F': r['F']}, s, 1, 3,
      'BCertW (world W: Tb + CG at colour rows, colour and PJ rows land, NoFix imposed): for every 2-cycle c,d of atom landings, B = u_{i-1} meet v_{i\'-1} has lam(B) <= B, or lam(B) a PJ w with lam(w) <= w, or B is a Cert1 row. FAILS: B = %d is a colour atom, lam(B) = %d is a cycle atom.' % (B, lb),
      'stored model /home/user/mordor/experiments/amalgamation/' + src + ' (samples source; refutation checked definitionally)'))
    break
for name, m, s, c, d, st, where in out:
    co = coords(s, c, d); co['source'] = where
    json.dump({'sets': m['sets'], 'F': FF(m), 'statement': st, 'coords': co}, open(C + name, 'w'))
    print(name, co)
