# Briefer run 33 (SAMPLES ONLY): stored W0 models with fix-free forward-closed colour sets.
# Loads every stored model file given (json list of {sets, F} or dict with 'sets','F', or .json.gz), dedupes, keeps W0
# models (definitional check, mdl.M.W0) and reports per model the sinks, 2-cycles, B, M_S for fix-free closed sets.
import sys, json, gzip, glob, hashlib, collections, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdl import M


def load(paths):
    seen = set(); out = []
    for p in paths:
        try:
            d = json.load(gzip.open(p)) if p.endswith('.gz') else json.load(open(p))
        except Exception:
            continue
        items = d if isinstance(d, list) else [d]
        for r in items:
            if not isinstance(r, dict):
                continue
            rr = r.get('models') if 'models' in r and 'sets' not in r else [r]
            for x in rr or []:
                if not isinstance(x, dict) or 'sets' not in x or 'F' not in x:
                    continue
                k = hashlib.md5(json.dumps([x['sets'], x['F']]).encode()).hexdigest()
                if k in seen: continue
                seen.add(k); out.append((p, x['sets'], x['F']))
    return out


if __name__ == '__main__':
    paths = []
    for a in sys.argv[1:]: paths += glob.glob(a)
    ms = load(paths)
    print('loaded', len(ms), 'distinct models', flush=True)
    keep = []
    for p, sets, F in ms:
        m = M(sets, F)
        if m.n > 70 or not m.W0(): continue
        if not m.mono(): continue
        keep.append((p, sets, F))
    print('W0 models', len(keep), flush=True)
    json.dump([dict(src=p, sets=s, F=F) for p, s, F in keep], open(sys.argv[0].replace('anat.py', '../runs/w0_pool.json'), 'w'))
