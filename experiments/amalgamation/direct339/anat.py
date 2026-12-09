# §339 ViolFix anatomy over stored W0 models and the VFm/VFc dumps (samples).
import sys, json, glob
sys.path.insert(0, '.'); sys.path.insert(0, '../separation')
from bank import M
files = [f for f in sorted(glob.glob('bank/*.json')) + sorted(glob.glob('brief335/cex/*.json')) + sorted(glob.glob('direct339/ks_VF*.json')) if not f.endswith('index.json')]
st = {}
def bump(k): st[k] = st.get(k, 0) + 1
for f in files:
    d = json.load(open(f)); ds = d if isinstance(d, list) else [d]
    for x in ds:
        F = json.loads(x['F']) if isinstance(x['F'], str) else x['F']; m = M(x['sets'], F)
        if not m.w0: continue
        L, n, le, h, bot, top = m.L, m.n, m.le, m.h, m.bot, m.top; phT = F[bot][top]
        fx = [q for q in m.atoms if m.fixed(q)]
        for w in range(n):
            if h[w] <= 2 or w == top or not le[phT][w]: continue
            for c in m.atoms:
                if not le[c][w]: continue
                for y in range(n):
                    if h[y] <= 2 or not le[y][w] or not le[L.meet[F[c][y]][w]][c]: continue
                    bump('viol'); fb = [q for q in fx if le[q][w]]
                    if not fb: bump('VF_FAIL')
                    if any(le[q][y] for q in fb): bump('fixed<=y')
                    if any(le[q][F[c][y]] for q in fb): bump('fixed<=F(c,y)')
                    lc = m.lam(c)
                    if any(le[q][lc] for q in fb): bump('fixed<=lam(c)')
                    if any(le[q][phT] for q in fb): bump('fixed<=phi(top)')
                    if any(q in m.desc(bot) for q in fb): bump('fixed on bot-desc')
                    if m.d is not None and m.fixed(m.d): bump('d fixed')
                    if any(le[q][L.meet[y][phT]] for q in fb): bump('fixed<=y^phi(top)')
                    yy = L.meet[F[c][y]][phT]
                    if F[bot][y] == c: bump('phi(y)=c')
print(json.dumps(st, indent=1))
