"""SAMPLES ONLY (not evidence): anatomy of the D2 witness in stored HU_1 cycle models.  For each internal edge p -> c with
T = hingeTop(bot, lam_p, lam_c): minimal flat y with T <= a(y); t = p meet c; whether t is flat; F(t,T); y vs T, t."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct418')
from vrf405 import load
for path in sys.argv[1:]:
    m = json.load(open(path)); m = m[0] if isinstance(m, list) else m
    L = load(m); F, le, h, n, R, a, lam, jn, bot = L['F'], L['le'], L['h'], L['n'], L['R'], L['a'], L['lam'], L['join'], L['bot']
    S = m['S']; sets = m['sets']
    meet = lambda x, y: next(z for z in range(n) if sets[z] == (sets[x] & sets[y]))
    out = []
    for p in S:
        for c in S:
            if c not in L['E'][p]: continue
            j = jn(lam(p), lam(c))
            pre = [z for z in range(n) if le[j][z] and le[F[bot][z]][z]]
            T = next(z for z in pre if all(le[z][w] for w in pre))
            ys = [y for y in R[1] if le[T][a(y)]]
            mins = [y for y in ys if not any(le[x][y] and x != y for x in ys)]
            t = meet(p, c)
            out.append((p, c, f'hT{h[T]}', 'mins', [(y, h[y], 'y<=T' if le[y][T] else '', 't<=y' if le[t][y] else '') for y in mins], 'ht', h[t], 'tflat', t in R[1], 'hF(t,T)', h[F[t][T]]))
    good = [o for o in out if o[4]]
    print(path.split('/')[-1][:40], f'D2 {len(good)}/{len(out)}')
    for o in good[:3]: print('   ', o)
