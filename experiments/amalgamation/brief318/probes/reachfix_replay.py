"""SAMPLES ONLY. ReachFix replay over every stored model in experiments/amalgamation (and extra files given):
a model counts if bank.M says W0 + n1 (w0, computed from the R-stages, independent of every SAT encoding).
ReachFix: from every colour (atom of Z that is a phi-value) some mu-fixed atom is reachable in the colour digraph K
(c -> e iff colour e <= lambda(c)), c itself included.  Also reported: FixHint (every bad pair has a fixed atom below
one of its landings) and LocalCG (every colour row with no colour gain has a fixed atom below its landing).
  python3 reachfix_replay.py [extra.json ...]"""
import sys, os, json, glob, itertools, collections
A = '/home/user/mordor/experiments/amalgamation'
sys.path.insert(0, A); sys.path.insert(0, os.path.join(A, '..', 'separation'))
import bank
files = sorted(glob.glob(A + '/**/*.json', recursive=True)) + sys.argv[1:]
seen = set(); cnt = collections.Counter(); fails = collections.defaultdict(list)
for f in files:
    try: d = json.load(open(f))
    except Exception: continue
    for i, m in enumerate(d if isinstance(d, list) else [d]):
        if not isinstance(m, dict) or 'sets' not in m or 'F' not in m: continue
        try:
            F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
            key = (tuple(m['sets']), json.dumps(F))
            if key in seen: continue
            seen.add(key)
            M = bank.M(m['sets'], F)
        except Exception: cnt['unreadable'] += 1; continue
        if not M.w0: continue
        cnt['W0 models'] += 1
        le = M.le; phi = M.F[M.bot]
        cols = [c for c in M.atoms if any(phi[w] == c for w in range(M.n))]
        if any(M.lam(c) is None for c in cols): cnt['a colour row does not land (not W0?)'] += 1; continue
        fx = {q for q in M.atoms if M.fixed(q)}
        cnt[f'fixed atoms {len(fx)}'] += 1
        K = {c: {e for e in cols if le[e][M.lam(c)]} for c in cols}
        def clos(X):
            X = set(X); ch = True
            while ch:
                ch = False
                for c in list(X):
                    if not K[c] <= X: X |= K[c]; ch = True
            return X
        rf = all(clos({c}) & fx for c in cols)
        cnt[f'ReachFix {rf}'] += 1
        if not rf: fails['ReachFix'].append(f'{os.path.relpath(f, A)}#{i} |L|{M.n}')
        bad = [(c, e) for c, e in itertools.combinations(cols, 2) if not K[c] & K[e]]
        fh = all(any(le[q][M.lam(c)] or le[q][M.lam(e)] for q in fx) for c, e in bad)
        cnt[f'FixHint {fh}'] += 1; cnt['with a bad pair'] += bool(bad)
        lcg = all(any(le[e][M.lam(c)] and e != c for e in cols) or any(le[q][M.lam(c)] for q in fx) for c in cols)
        cnt[f'LocalCG(colour rows) {lcg}'] += 1
print(dict(cnt))
for k, v in fails.items(): print(k, 'FAILS on', len(v), v[:10])
