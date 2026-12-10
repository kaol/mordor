# brief run 36, SAMPLES ONLY: structure of the envN-clean candidate cuts on stored W0 + n1 models (pool_w0.json).
#   python3 explore1.py pool_w0.json
import sys, itertools, collections
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from envlib import E, load
T = collections.Counter(); ex = collections.defaultdict(list)
for k, (x, m) in enumerate(load(sys.argv[1])):
    s = E(m)
    if s.h[s.top] < 3 or not s.cuts: continue
    world = 'RN4' if s.rn4world() else 'W0cut'
    T[world] += 1
    cl = set(s.clean()); cuts = s.cuts; le = s.le
    maxc = [w for w in cuts if not any(w2 != w and le[w][w2] for w2 in cuts)]
    minc = [w for w in cuts if not any(w2 != w and le[w2][w] for w2 in cuts)]
    hard = [y for y in s.hi if s.phi[y] in s.atoms and le[s.envN(s.phi[y], y)][s.phi[y]]]
    def tally(name, ok):
        T[world, name, ok] += 1
        if not ok and len(ex[world, name]) < 4: ex[world, name].append(k)
    tally('someClean', bool(cl))
    tally('someMaxClean', any(w in cl for w in maxc))
    tally('allMaxClean', all(w in cl for w in maxc))
    tally('someMinClean', any(w in cl for w in minc))
    tally('noHard', not hard)
    tally('phiTopClean', s.phT in cl)
    # closure of clean cuts
    mc = jc = True
    for a, b in itertools.combinations(cl, 2):
        mt = s.meet[a][b]; jn = s.join[a][b]
        if mt in cuts and mt not in cl: mc = False
        if jn in cuts and jn not in cl: jc = False
    tally('cleanMeetClosed', mc); tally('cleanJoinClosed', jc)
    # dirty upward closure: dirty w < w' cut => ... ; is the clean set an up-set within the cuts?
    tally('cleanUpSet', all(w2 in cl for w in cl for w2 in cuts if le[w][w2]))
    tally('cleanDownSet', all(w2 in cl for w in cl for w2 in cuts if le[w2][w]))
for k, v in sorted(T.items(), key=str): print(k, v)
for k, v in ex.items(): print('fail examples', k, v)
