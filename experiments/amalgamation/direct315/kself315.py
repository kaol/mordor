"""§315 replay-only (samples): in models refuting per-pair SelfClose, is the self-landing violator v the common landing of
>= 2 self-colours (kSelf / twoSelf shape), of one self-colour, or of no self-colour?"""
import json, sys, collections
sys.path.insert(0, '..'); sys.path.insert(0, '../../separation')
import uc_probe as U
cnt = collections.Counter()
for fn in sys.argv[1:]:
    for m in json.load(open(fn)):
        L = U.ss.Lat(m['sets']); F = m['F']; colv, info = U.check(L, F, frozenset({'selfBad'})); le = L.le
        lam = info['lam']; cols = info['cols']
        for v in info['viol']:
            sl = [c for c in cols if lam[c] == v and le[c][v]]
            nl = [c for c in cols if lam[c] == v and not le[c][v]]
            atoms_v = [c for c in cols if le[c][v]]
            cnt[('selfLanders %d' % min(len(sl), 2), 'otherLanders %d' % min(len(nl), 2), 'v=join of its self-landers' if len(sl) >= 2 and L.join[sl[0]][sl[1]] == v else '-')] += 1
for k, c in cnt.most_common(): print(c, k)
