# SAMPLES ONLY + bank: the landing-image map pi(q) = Phi_q(lam_q) on on-time rows q of R_k.
#  IDEM : every on-time q whose image p = pi(q) is on-time (p in R_k, h p = k, p != top) has pi(p) = p
#  EXI  : some on-time q has on-time image
#  MUT  : (calibrated mutant) every on-time q with on-time image has pi(q) = q  (names q itself)
import sys, json, glob, collections, hashlib, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf import C
import separator_stages as ss
A = '/home/user/mordor/experiments/amalgamation/'
files = glob.glob(A + 'verdict344/rg2_*.json') + glob.glob(A + 'direct345/rg3_*.json') + glob.glob(A + 'direct347/*.json') + glob.glob(A + 'verdict346/*.json') + glob.glob(A + 'brief346/runs/*.json')
bank = glob.glob(A + 'bank/*.json')
def pi(c, q):
    lam = c.land(q)[1]
    return None if lam is None else c.Phi(q, lam)
def ev(c):
    on = set(c.ontime()); img = {q: pi(c, q) for q in on}
    hi = {q: p for q, p in img.items() if p in on}
    return dict(IDEM=all(pi(c, p) == p for p in hi.values()), EXI=bool(hi), MUT=all(p == q for q, p in hi.items()))
for name, fl in (('bank', bank), ('samples', files)):
    seen = set(); T = collections.Counter()
    for f in fl:
        try: Ms = json.load(open(f))
        except Exception: continue
        if not isinstance(Ms, list): Ms = [Ms]
        for M in Ms:
            if not isinstance(M, dict) or 'sets' not in M or 'F' not in M: continue
            key = hashlib.md5(json.dumps([M['sets'], M['F']]).encode()).hexdigest()
            if key in seen: continue
            seen.add(key)
            try: L = ss.Lat(M['sets'])
            except Exception: continue
            for k in range(2, L.height - 1):
                try: c = C(M['sets'], M['F'], k, L)
                except Exception: continue
                if not (c.world() and c.diagfree()): continue
                r = ev(c); T['k%d' % k, 'models'] += 1
                for x, v in r.items():
                    if not v: T['k%d' % k, x + ' fails'] += 1
    print(name, '(samples only)' if name == 'samples' else '(bank replay, exact per model)', dict(sorted(T.items())))
