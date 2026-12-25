"""brief390 atomflat390.py (samples only): at T = T_joint of each minimal set of each stored HU0 model, compare F(t,T)
for the trace atoms t with W = F(0,T); report v = join of trace atoms, whether v <= W, and which rows lie below
W v t_c (t_c a trace atom of c) / below F(t,T) v t."""
import sys, os
from replay390 import analyse
for fn in sys.argv[1:]:
    m, res = analyse(fn)
    if not m.HU0: continue
    for r in res:
        C = r['C']; T = r['Tj']; W = m.F[0][T]
        Ft = {t: m.F[t][T] for t in C.tatoms}
        v = m.join(C.tatoms)
        lab = ['-' if x is None else x for x in r['lab']]
        flat = all(Ft[t] == W for t in C.tatoms)
        rows_cov = [c for c in C.S if any(m.le[c][m.jn[Ft[t]][t]] for t in C.tatoms if m.le[t][c])]
        tag = 'HYP' if not r['pins'] else 'pins'
        print(f"{os.path.basename(fn)[:34]:34s} {str(r['cyc']):28s} {str(lab):34s} J {r['J']} Tj {T} top {m.top} W {W}(h{m.h[W]}) Ft {Ft} flat {int(flat)} v {v}(h{m.h[v]}) v<=W {int(m.le[v][W])} u {m.u} rows<=F(t,T)vt {len(rows_cov)}/{len(C.S)} {tag}")
