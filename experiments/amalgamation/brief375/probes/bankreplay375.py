"""brief375 bankreplay375.py — bank replay (no search): evaluate the brief's candidates on every banked model.
For each model (sets, F, k) of experiments/amalgamation/bank/*.json: does a cycle of height-k rows exist (NCCr)?
Then the hypotheses: HU_{k-1}, top not in R_k (TopBandK), top not in R_{k+1} (TopBandW), TK_k (StageC1+), R_{k+1}
tight (StageTight), and for every chordless cycle found (verify375's shortest cycle) whether a point flat over its meet
is full (MeetFlatFull). A candidate FAILS on a model iff its hypothesis holds and a cycle exists.
  python3 bankreplay375.py"""
import sys, json, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
import verify375
fails = {}
rows = 0
for fn in sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json')):
    if fn.endswith('index.json'): continue
    try: M = json.load(open(fn))
    except Exception: continue
    Ms = M if isinstance(M, list) else [M]
    for i, m in enumerate(Ms):
        if not isinstance(m, dict) or 'F' not in m or 'sets' not in m or 'k' not in m: continue
        k = m['k']
        if k < 2: continue
        spec = f'HU{k-1}+TO{k}+TO{k+1}+TK{k}+T{k+1}_{k+1}+TO{k-1}'
        try: res, S, info = verify375.check(m['sets'], m['F'], k, spec)
        except Exception as ex: print('skip', fn, ex); continue
        rows += 1
        if not S: continue
        L = ss.Lat(m['sets']); F = m['F']; top = L.top
        mff = None
        if info:
            t = info['meet']; mff = any(L.le[F[t][r]][t] and F[r][top] == top for r in range(L.n))
        cand = {'TopBandK': res[f'HU{k-1}'] and res[f'TO{k}'], 'TopBandW': res[f'HU{k-1}'] and res[f'TO{k+1}'],
                'TopBand': res[f'HU{k-1}'] and res[f'TO{k-1}'], 'StageC1+': res[f'TK{k}'], 'StageTight': res[f'T{k+1}_{k+1}'],
                'MeetFlatFull(conclusion false)': (res[f'HU{k-1}'] and mff is False)}
        print(os.path.basename(fn), i, 'k', k, 'cycle len', len(info['cycle']) if info else None, 'meet h', info['hmeet'] if info else None,
              'flatfull-over-meet', mff, {a: b for a, b in cand.items() if b}, flush=True)
        for a, b in cand.items():
            if b: fails.setdefault(a, []).append(os.path.basename(fn))
print('models replayed', rows)
print('candidate failures (hypothesis holds and a cycle exists):', {a: len(b) for a, b in fails.items()})
for a, b in fails.items(): print('  ', a, b)
