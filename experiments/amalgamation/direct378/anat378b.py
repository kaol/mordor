"""§34.3z³⁷⁸ anat378b.py (samples only): minimal full points (minimal r with F(r,⊤) = ⊤) on banked k = 2 HU_1 cycle
models: how many, heights, how many flat over ⊥ (bridges), whether column ⊤'s ascent endpoint u is minimal full."""
import json, sys
sys.path.insert(0, '../verdict375'); import vrf375
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
for ent in json.load(open('../bank/index.json')):
    m = json.load(open('../bank/' + ent['file']))
    if isinstance(m, list): m = next((x for x in m if isinstance(x, dict) and 'F' in x), None)
    if not isinstance(m, dict) or m.get('k') != 2 or 'F' not in m: continue
    try: d = vrf375.run(m['sets'], m['F'], 2)
    except Exception: continue
    if not d['HU'][1] or d['shortest'] is None: continue
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top
    Fu = [r for r in range(n) if F[r][top] == top]
    Mn = [r for r in Fu if not any(s != r and le[s][r] for s in Fu)]
    u = 0
    while F[u][top] != top: u = F[u][top]
    print(ent['file'][:34].ljust(34), '|minfull|', len(Mn), 'h', sorted(h[r] for r in Mn), 'flat', sum(F[0][r] == 0 for r in Mn),
          '| u', u, 'h', h[u], 'u minimal', u in Mn, 'u flat', F[0][u] == 0)
