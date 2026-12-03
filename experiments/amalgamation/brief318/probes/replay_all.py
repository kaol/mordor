"""Bank/stored-model replay (SAMPLES ONLY; definitions, no SAT) of the brief-run-28 columns.
  python3 replay_all.py COLS FILE.json [FILE.json ...]
Counts, per column, the stored models on which the column is True (= a model of the column's hypotheses, i.e. a
counterexample for KS/KAS/KJS/SL/HW/HWc; for STX a contradiction with the Lean lemma selfStar_land)."""
import sys, os, json, collections, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ks_probe as K
cols = sys.argv[1].split(','); files = sys.argv[2:]
cnt = collections.Counter(); hits = collections.defaultdict(list); seen = set(); nm = 0
for f in files:
    try: d = json.load(open(f))
    except Exception: continue
    d = d if isinstance(d, list) else [d]
    for i, m in enumerate(d):
        if not isinstance(m, dict) or 'sets' not in m or 'F' not in m: continue
        F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        key = (tuple(m['sets']), json.dumps(F))
        if key in seen: continue
        seen.add(key); nm += 1
        try: colv, info = K.check(K.ss.Lat(m['sets']), F)
        except Exception as e: cnt['ERR'] += 1; continue
        for c in cols:
            if colv.get(c): cnt[c] += 1; hits[c].append(f'{os.path.relpath(f, "/home/user/mordor/experiments/amalgamation")}#{i}')
        cnt['Wp'] += bool(colv.get('PH'))
print(f'distinct stored models {nm}; PH (W+ and hint fails) {cnt["Wp"]}; errors {cnt["ERR"]}')
for c in cols: print(f'  {c}: True on {cnt[c]}   e.g. {hits[c][:6]}')
