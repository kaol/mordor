"""§34.3z³⁷⁸ anat378c.py (samples only): per cycle edge c -> e, J = λ_c ⊔ λ_e: is J full (F(J,⊤) = ⊤)? h(J)?
does a bridge lie below J? is λ_c or λ_e full?"""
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
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= 3: return u
            u = F[x][u]
    br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
    cyc = d['shortest']; out = []
    for i in range(len(cyc)):
        c, e = cyc[i], cyc[(i + 1) % len(cyc)]; J = jn[lam(c)][lam(e)]
        out.append((h[J], 'F' if F[J][top] == top else '-', 'B' if any(le[r][J] for r in br) else '-', 'l' if F[lam(c)][top] == top else '-'))
    print(ent['file'][:34].ljust(34), ' '.join(f'{a}{b}{c}{dd}' for a, b, c, dd in out))
