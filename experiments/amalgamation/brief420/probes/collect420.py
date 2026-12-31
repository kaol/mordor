"""List stored models (bank, brief/verdict/direct dirs) that satisfy HU_1 and carry a cycle set S (lib420 brute force)."""
import glob, json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief420/probes')
from lib420 import M
A = '/home/user/mordor/experiments/amalgamation/'
pats = ['bank/*.json', 'verdict417/m_*.json', 'direct418/m_*.json', 'direct419/m_*.json', 'brief417/cex/*.json',
        'direct41[0-7]/m_*.json', 'brief41[0-9]/cex/*.json', 'verdict41[0-9]/*.json']
seen = set(); out = []
for pat in pats:
    for p in sorted(glob.glob(A + pat)):
        if p in seen: continue
        seen.add(p)
        try:
            d = json.load(open(p)); d = d[0] if isinstance(d, list) else d
            if not isinstance(d, dict) or 'F' not in d or 'sets' not in d or d.get('k', 2) != 2 or not d.get('S'): continue
            mm = M(d)
        except Exception as e:
            continue
        if mm.HU(1) and mm.is_cycle_set():
            out.append(p)
print(len(out))
json.dump(out, open('/home/user/mordor/experiments/amalgamation/brief420/runs/hu1models.json', 'w'), indent=0)
