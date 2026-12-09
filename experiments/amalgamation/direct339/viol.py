# §339: Tb_w-violator anatomy at candidate cuts, over stored models (samples, not evidence).
import sys, json, glob, os
sys.path.insert(0, '.'); sys.path.insert(0, '../separation')
from bank import M
def load(f):
    d = json.load(open(f)); ds = d if isinstance(d, list) else [d]
    out = []
    for x in ds:
        F = json.loads(x['F']) if isinstance(x['F'], str) else x['F']; out.append(M(x['sets'], F))
    return out
files = sorted(glob.glob('bank/*.json')) + sorted(glob.glob('brief335/cex/*.json'))
files = [f for f in files if not f.endswith('index.json')]
stats = {}
def bump(k): stats[k] = stats.get(k, 0) + 1
for f in files:
    try: ms = load(f)
    except Exception as e: continue
    for m in ms:
        if not m.w0: continue
        L, F, n, le, h, bot, top = m.L, m.F, m.n, m.le, m.h, m.bot, m.top
        phT = F[bot][top]
        cuts = [w for w in range(n) if h[w] > 2 and w != top and le[phT][w]]
        bump('models'); fx = [q for q in m.atoms if m.fixed(q)]
        if not cuts: bump('nocut'); continue
        atomcut = False
        for w in cuts:
            viol = []
            for c in m.atoms:
                if not le[c][w]: continue
                ys = [y for y in range(n) if h[y] > 2 and le[y][w] and le[L.meet[F[c][y]][w]][c]]
                if ys: viol.append((c, ys))
            if not viol: atomcut = True; continue
            for c, ys in viol:
                bump('viol')
                if m.fixed(c): bump('viol_fixed')
                lc = m.lam(c)
                if lc is not None and not le[lc][w]: bump('viol_lam_not_le_w')
                if any(le[q][w] for q in fx): bump('viol_fixed_below_w')
                mc = m.mu(c)
                if mc is not None and m.fixed(mc): bump('viol_mu_fixed')
                if lc is not None and lc in m.Z: bump('viol_lam_in_Z')
                # is some violating y on c's own descent?
                if any(y in m.desc(c) for y in ys): bump('viol_y_on_desc')
        bump('atomcut' if atomcut else 'no_atomcut')
        if not atomcut: bump('no_atomcut_fixed=%d' % len(fx))
print(json.dumps(stats, indent=1))
