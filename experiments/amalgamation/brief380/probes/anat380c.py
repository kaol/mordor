"""brief380 anat380c.py (SAMPLES ONLY): is some bridge a value F(⊥,B) of a high column B (h B >= 4)? Which B?
Also: F(x,B) values for atoms x; the set of bridges; for each bridge r, the minimal high B with F(⊥,B) = r (if any)."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/verdict375'); import vrf375
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
B = '/home/user/mordor/experiments/amalgamation/bank/'
for ent in json.load(open(B + 'index.json')):
    m = json.load(open(B + ent['file'])); m = m if isinstance(m, dict) else next((x for x in m if isinstance(x, dict) and 'F' in x), None)
    if not m or m.get('k') != 2: continue
    try: d = vrf375.run(m['sets'], m['F'], 2)
    except Exception: continue
    if d['shortest'] is None or not d['HU'][1]: continue
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top
    flat = lambda r: F[0][r] == 0; full = lambda r: F[r][top] == top
    hi = [y for y in range(n) if h[y] >= 4]
    vals = sorted({F[0][y] for y in hi})
    brv = [z for z in vals if flat(z) and full(z)]
    nfv = [z for z in vals if flat(z) and not full(z)]
    print(f'{ent["file"][:36]:36} φ(high) values h={[h[z] for z in vals]} bridges among them={len(brv)} flat-nonfull={len(nfv)} '
          f'nonflat={len([z for z in vals if not flat(z)])}')
