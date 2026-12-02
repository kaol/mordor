r"""brief run 26 (briefer): REPLAY-ONLY anatomy of stored models (samples only, never evidence).
For each stored model (keys 'sets', 'F') that satisfies W and hint-fails (uc_probe.check column V0), compute:
  K-digraph on colours: c -> e iff colour e <= lambda(c) (CG: every c has an out-neighbour != c);
  its strongly connected components, the sink SCCs (no edge leaving), and forward closures cl(P) of each bad pair P;
  bad pairs, the frontier pair-joins of each bad pair (as in uc_probe.check: landings + low meets of two high descent
  elements whose two index parents are high), the D_p violators (pair-joins m with lambda(m) <= m).
Reports, per model:
  sinkIn  : some violator lies on the frontier of a bad pair BOTH of whose colours lie in one sink SCC
  sinkAny : some violator lies on the frontier of a bad pair with at least one colour in a sink SCC
  clAll   : for EVERY bad pair P, some violator lies on the frontier of a bad pair inside cl(P)
  pure    : every colour row lands at an atom (pure-atom regime)
usage: python3 anat36.py FILE.json [FILE.json ...]"""
import sys, json, itertools, collections
import tight_probe as tp
ss = tp.ss

def analyse(L, F):
    n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Zs = {y for y in range(n) if phi[y] == bot}
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next((j for j, z in enumerate(desc(x)) if h[z] <= 2), None)
    def lam(x):
        j = lidx(x); return None if j is None else desc(x)[j]
    atoms = [x for x in range(n) if h[x] == 1]
    cols = [c for c in atoms if c in Zs and any(phi[w] == c for w in range(n))]
    PJ = [m for m in Zs if h[m] == 2 and sum(le[c][m] for c in cols) >= 2]
    if any(lam(c) is None for c in cols): return None
    K = {c: {d for d in cols if le[d][lam(c)]} for c in cols}
    bad = [(c, c2) for c, c2 in itertools.combinations(cols, 2) if not (K[c] & K[c2])]
    if not bad: return None
    viol = [m for m in PJ if lam(m) is not None and le[lam(m)][m]]
    fr = {}
    for c, c2 in bad:
        u = desc(c)[:lidx(c)]; v_ = desc(c2)[:lidx(c2)]
        f = {lam(c), lam(c2)}
        for j in range(1, len(u)):
            for k in range(1, len(v_)):
                if h[L.meet[u[j - 1]][v_[k]]] > 2 and h[L.meet[u[j]][v_[k - 1]]] > 2: f.add(L.meet[u[j]][v_[k]])
        fr[c, c2] = {m for m in f if m in PJ}
    # SCCs of K
    reach = {c: set() for c in cols}
    for c in cols:
        st = [c]; seen = set()
        while st:
            x = st.pop()
            for e in K[x]:
                if e not in seen: seen.add(e); st.append(e)
        reach[c] = seen
    scc = {c: frozenset(e for e in cols if (e == c or e in reach[c]) and (c == e or c in reach[e])) for c in cols}
    sinks = {s for s in set(scc.values()) if all(e in s for x in s for e in K[x])}
    dirty = {P for P in bad if any(v in fr[P] for v in viol)}
    sinkIn = any(any(set(P) <= s for s in sinks) for P in dirty)
    sinkAny = any(any(x in s for s in sinks for x in P) for P in dirty)
    cl = lambda P: {P[0], P[1]} | reach[P[0]] | reach[P[1]]
    clAll = all(any(set(Q) <= cl(P) for Q in dirty) for P in bad)
    badInSink = [P for P in bad if any(set(P) <= s for s in sinks)]
    pure = all(h[lam(c)] == 1 for c in cols)
    sinkB = [s for s in sinks if any(set(P) <= s for P in bad)]
    allSinks = all(any(set(P) <= s for P in dirty) for s in sinkB)
    edgeIn = any(any(set(P) <= s for s in sinks) and (P[1] in K[P[0]] or P[0] in K[P[1]]) for P in dirty)
    Nb = lambda P: {P[0], P[1]} | K[P[0]] | K[P[1]]
    Nb2 = lambda P: set().union(*[{x} | K[x] for x in Nb(P)])
    insink = [P for P in bad if any(set(P) <= s for s in sinks)]
    nbAll = all(any(set(Q) <= Nb(P) for Q in dirty) for P in insink)
    nb2All = all(any(set(Q) <= Nb2(P) for Q in dirty) for P in insink)
    hs = lambda P: h[lam(P[0])] + h[lam(P[1])]
    mx = max((hs(P) for P in insink), default=None)
    maxP = [P for P in insink if hs(P) == mx]
    pureS = all(all(h[lam(c)] == 1 for c in s) for s in sinkB)
    mhSome = (not insink) or any(P in dirty for P in maxP)
    mhAll = (not insink) or all(P in dirty for P in maxP)
    cleanIn = [P for P in insink if P not in dirty]
    moveOK = all(any(Q != P and set(Q) <= Nb(P) for Q in bad) for P in cleanIn)
    return dict(moveOK=moveOK, nClean=len(cleanIn), mhSome=mhSome, mhAll=mhAll, pureS=pureS, nbAll=nbAll, nb2All=nb2All, nSinkB=len(sinkB), allSinks=allSinks, edgeIn=edgeIn, n=n, H=L.height, cols=cols, K={c: sorted(K[c]) for c in cols}, bad=bad, viol=viol, dirty=sorted(dirty),
                sinks=[sorted(s) for s in sinks], badInSink=badInSink, sinkIn=sinkIn, sinkAny=sinkAny, clAll=clAll, pure=pure,
                lamh={c: h[lam(c)] for c in cols})

def main():
    tot = collections.Counter(); seen = set()
    for fn in sys.argv[1:]:
        Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]
        for m in Ms:
            if 'F' not in m or 'sets' not in m: tot['noF'] += 1; continue
            key = json.dumps(m['sets']) + json.dumps(m['F'])
            if key in seen: continue
            seen.add(key)
            F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
            L = ss.Lat(m['sets']); r = analyse(L, F)
            if r is None: tot['skip'] += 1; continue
            tot['models'] += 1
            if not r['viol']: tot['noViol'] += 1; continue
            tot['withViol'] += 1; tot['nSinkB=%d' % r['nSinkB']] += 1
            for k in ('sinkIn', 'sinkAny', 'clAll', 'pure', 'allSinks', 'edgeIn', 'nbAll', 'nb2All', 'mhSome', 'mhAll'):
                pass
            for k in ():
                tot[k] += r[k]
            for k in ('sinkIn', 'sinkAny', 'clAll', 'pure', 'allSinks', 'edgeIn', 'nbAll', 'nb2All'): tot[k] += r[k]
            if r['badInSink']:
                tot['moveOK'] += r['moveOK']; tot['withCleanInSink'] += r['nClean'] > 0; tot['moveOK&clean'] += r['moveOK'] and r['nClean'] > 0
                tot['inSink:pureS' if r['pureS'] else 'inSink:mixed'] += 1
                tot['mhSome|' + ('pure' if r['pureS'] else 'mixed')] += r['mhSome']; tot['mhAll|' + ('pure' if r['pureS'] else 'mixed')] += r['mhAll']
            tot['badInSinkNonempty'] += bool(r['badInSink'])
            tot['sinkIn_given_badInSink'] += bool(r['badInSink']) and r['sinkIn']
            if r['badInSink'] and not r['moveOK']:
                print(fn.split('/')[-1], 'idx', Ms.index(m), {k: r[k] for k in ('n', 'H', 'K', 'bad', 'viol', 'dirty', 'sinks', 'sinkIn', 'clAll', 'pure', 'lamh')})
    print('SAMPLES ONLY:', dict(tot))

if __name__ == '__main__':
    main()
