"""§34.3z³⁷⁹ anat379.py (samples only): per edge c -> e of the shortest cycle in the banked k = 2 HU_1 cycle models,
whether a bridge lies below J = λ_c ⊔ λ_e, against: peak (c ≤ λ_e too), h(J), F(⊥,J) ≤ J (prefixed), e a sink of the
core's edge relation, the number of height-3 elements below J, whether λ_c ⊓ λ_e = e."""
import json, sys, collections
sys.path.insert(0, '../verdict375'); import vrf375
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
st = collections.Counter()
for ent in json.load(open('../bank/index.json')):
    m = json.load(open('../bank/' + ent['file']))
    if isinstance(m, list): m = next((x for x in m if isinstance(x, dict) and 'F' in x), None)
    if not isinstance(m, dict) or m.get('k') != 2 or 'F' not in m: continue
    try: d = vrf375.run(m['sets'], m['F'], 2)
    except Exception: continue
    if not d['HU'][1] or d['shortest'] is None: continue
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
    def lam(x):
        u = top
        for _ in range(n + 2):
            if h[u] <= 3: return u
            u = F[x][u]
    br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
    cyc = d['shortest']; line = []
    for i in range(len(cyc)):
        c, e = cyc[i], cyc[(i + 1) % len(cyc)]; J = jn[lam(c)][lam(e)]
        f = dict(B=any(le[r][J] for r in br), peak=le[c][lam(e)], hJ=h[J], pre=le[F[0][J]][J],
                 n3=sum(1 for z in range(n) if h[z] == 3 and le[z][J]), meet_e=mt[lam(c)][lam(e)] == e)
        st[(f['B'], f['peak'], f['hJ'], f['pre'])] += 1
        line.append(('B' if f['B'] else '-') + ('p' if f['peak'] else '-') + str(f['hJ']) + ('f' if f['pre'] else '-') + str(f['n3']))
    print(ent['file'][:34].ljust(34), ' '.join(line))
print('(B, peak, h J, F(⊥,J) <= J) counts:'); [print(' ', k, v) for k, v in sorted(st.items(), key=str)]
