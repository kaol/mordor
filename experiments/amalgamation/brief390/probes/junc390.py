"""brief390 junc390.py (bank replay, samples only): for every minimal successor-closed set C of every stored k = 2 model,
the rows x of C with x <= u (junctions are among them) and T_x = least F_x-prefixed T >= J (T_x <= T_u when x <= u).
Reports per hypothesis class (RGSH-hyp: HU0 and carried trace-meet edges region-clean; JTMU-hyp: all region-clean)
whether some row x <= u of C has T_x = top (JunctionTop), and the counts."""
import sys, os
from replay390 import analyse
tot = {}
for fn in sys.argv[1:]:
    try: m, res = analyse(fn)
    except AssertionError as ex: continue
    for r in res:
        C = r['C']; top = m.top; le = m.le
        car = lambda c, e, t: any(c in m.E[p] and le[t][p] for p in C.S if p != c)
        carp = [p for p in r['pins'] if car(p[0], p[1], p[2])]
        low = [x for x in C.S if le[x][m.u]]
        Tx = {x: m.least(C.J, [x]) for x in low}
        jt = any(Tx[x] == top for x in low)
        cls = []
        if m.HU0 and not carp: cls.append('RGSH')
        if m.HU0 and not r['pins']: cls.append('JTMU')
        if m.HU0: cls.append('HU0')
        for c in cls:
            a = tot.setdefault(c, [0, 0, 0, []])
            a[0] += 1; a[1] += jt; a[2] += (r['Tu'] == top)
            if not jt: a[3].append(f"{os.path.basename(fn)}:{r['cyc']} low={low} Tx={Tx} J={r['J']} Tu={r['Tu']} top={top}")
        if 'RGSH' in cls: print(f"{os.path.basename(fn):40s} {r['cyc']} rows<=u {low} T_x {Tx} J {r['J']} Tu {r['Tu']} top {top} JunctionTop {int(jt)}")
for c, (h, j, tu, l) in tot.items():
    print(f'{c}: minimal sets {h}, some row x<=u with T_x=top: {j}, T_u=top: {tu}')
    for s in l[:6]: print('   no:', s)
