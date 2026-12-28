"""brief407 rep407.py: BANK REPLAY (exact on each stored model; the corpus is the bank, not a lattice search).

For every stored k = 2 model (bank/*.json, all s3xx/s4xx; direct406 dumps) and EVERY cycle set S of its rows (all
subsets of the core when the core has <= 12 rows, else the stored S and the core itself), evaluate by brute force
(bf407.py, written from the statements):
  world      HU_0 and HT at every trace atom of S (atoms below a row of S)
  JointPrefix(2)  F(t,J) <= J for t = bot and every trace atom t          (J = join of the lines of S)
  PJ(2)      F(bot,J) <= J
  BJ(2)      J <= b(J)
  JB         JBridge: some flat y with J <= F(y,J)
  mutant hypotheses (nearest refuted relatives, s406_jfp / s406_jbridge_hu0):
  mw_p       HU_0 and HT only at the atoms t <= p = F(bot,J) (JFP's hypothesis) -> PJ / BJ / JointPrefix / PPre
  FlatCross(2)  every column-J chain point not above J is flat
  PPre(2)    F(p,J) <= J;  JFix(2)  F(p,J) = J;  JointPrefix_p(2)  F(t,J) <= J for t = bot and trace atoms t <= p
Also tallies the closed cycle sets (every row has an S-predecessor) separately (prefix closed_).
Prints per branch (J = top / J != top) the number of (model, S) pairs in each hypothesis and the failures, and lists
each failing pair."""
import json, glob, sys, itertools, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief407/probes')
from bf407 import Lat, Model

A = '/home/user/mordor/experiments/amalgamation/'
files = sorted(glob.glob(A + 'bank/*.json')) + sorted(glob.glob(A + 'direct406/*.json.json')) + sorted(glob.glob(A + 'brief407/runs/r*/cc407_*.json')) + sorted(glob.glob(A + 'brief407/cex/*.json'))
C = collections.Counter(); FAIL = collections.defaultdict(list)
for fn in files:
    try: Mj = json.load(open(fn))
    except Exception: continue
    Ms = Mj if isinstance(Mj, list) else [Mj]
    for mi, m in enumerate(Ms):
        if not isinstance(m, dict) or 'F' not in m or 'sets' not in m or m.get('k', 2) != 2: continue
        L = Lat(m['sets']); M = Model(L, m['F'])
        if not M.HU0(): continue
        R = sorted(M.core())
        cands = []
        if len(R) <= 12:
            for r in range(2, len(R) + 1):
                cands += [list(c) for c in itertools.combinations(R, r)]
        else:
            cands = [R] + ([sorted(m['S'])] if m.get('S') else [])
        le = L.le; F = M.F
        for S in cands:
            if not M.is_cycle_set(S): continue
            J = M.J(S); p = F[0][J]; br = 'Jtop' if J == L.top else 'Jlow'
            bJ = M.b(J)
            PJ = le[p][J]; JP = PJ and all(le[F[t][J]][J] for t in M.trace_atoms(S))
            BJ = le[J][bJ]; JB = bool(M.jbridge_witnesses(S))
            PP = le[F[p][J]][J]; JFix = F[p][J] == J
            ch = [0]
            while F[ch[-1]][J] != ch[-1]: ch.append(F[ch[-1]][J])
            FC = all(M.flat(x) for x in ch if not le[J][x])
            JPp = PJ and all(le[F[t][J]][J] for t in M.trace_atoms(S) if le[t][p])
            name = fn.split('/')[-1] + (f'[{mi}]' if len(Ms) > 1 else '')
            closed = all(any(c in M.succ[d] for d in S) for c in S)
            if M.traceHT(S) and closed:
                C[('world_closed', br)] += 1
                for nm, ok in (('JointPrefix', JP), ('JointPrefix_p', JPp), ('PPre', PP), ('BJ', BJ), ('JB', JB)):
                    if not ok: C[('closed_' + nm + '_fail', br)] += 1; FAIL['closed_' + nm].append((name, S, J))
            if M.traceHT(S):
                C[('world', br)] += 1
                for nm, ok in (('JointPrefix', JP), ('JointPrefix_p', JPp), ('PJ', PJ), ('PPre', PP), ('JFix', JFix), ('BJ', BJ), ('FlatCross', FC), ('JB', JB)):
                    if not ok: C[(nm + '_fail', br)] += 1; FAIL[nm].append((name, S, J))
            atoms_p = [t for t in range(L.n) if L.h[t] == 1 and le[t][p]]
            if all(M.HT_at(t) for t in atoms_p):
                C[('mw_p', br)] += 1
                for nm, ok in (('PJ', PJ), ('BJ', BJ), ('JointPrefix', JP), ('PPre', PP), ('JointPrefix_p', JPp), ('FlatCross', FC)):
                    if not ok: C[('mw_p_' + nm + '_fail', br)] += 1; FAIL['mw_p_' + nm].append((name, S, J))
for k in sorted(C): print(k, C[k])
for nm, L_ in FAIL.items():
    files_ = sorted({x[0] for x in L_})
    print(nm, 'failing models:', len(files_), files_[:12])
