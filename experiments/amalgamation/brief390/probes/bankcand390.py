"""brief390 bankcand390.py (bank replay, samples only): every minimal successor-closed set C of every stored k = 2 model.
Columns per candidate: the hypothesis holds on C (h) and the conclusion fails (x = counterexample).
  JTMU  : HU0, region HT at every trace-meet edge        => J = top
  RGS   : HU0, region HT at carried trace-meet edges      => J = top        (refuted, §389)
  RGSH  : HU0, region HT at carried trace-meet edges      => T_u = top      (lead)
  RJP   : HU0, region HT                                  => T_joint = top
  TA2   : HU0, region HT                                  => C carries >= 3 edge atoms
  HGL   : HU0, HO                                         => J = top        (refuted at width 23)
  NCR   : no change edge, region HT (no world)            => J = top"""
import sys, os
from replay390 import analyse
tot = {}
for fn in sys.argv[1:]:
    try: m, res = analyse(fn)
    except AssertionError as ex: print(os.path.basename(fn), 'ASSERT', ex); continue
    for r in res:
        C = r['C']; top = m.top; le = m.le; F = m.F
        car = lambda c, e, t: any(c in m.E[p] and le[t][p] for p in C.S if p != c)
        pins = r['pins']; carp = [p for p in pins if car(p[0], p[1], p[2])]
        HO = all(le[e][m.jn[F[t][T]][t]] for (c, e, t) in C.tme for T in range(m.n) if le[m.jn[C.lines[c]][C.lines[e]]][T] and le[F[t][T]][T])
        eat = sorted({t for (c, e, t) in C.tme})
        hyp = dict(JTMU=m.HU0 and not pins, RGS=m.HU0 and not carp, RGSH=m.HU0 and not carp, RJP=m.HU0 and not pins,
                   TA2=m.HU0 and not pins, HGL=m.HU0 and HO, NCR=(not C.che) and not pins)
        bad = dict(JTMU=r['J'] != top, RGS=r['J'] != top, RGSH=r['Tu'] != top, RJP=r['Tj'] != top, TA2=len(eat) <= 2,
                   HGL=r['J'] != top, NCR=r['J'] != top)
        for k in hyp:
            a = tot.setdefault(k, [0, 0, []])
            if hyp[k]:
                a[0] += 1
                if bad[k]: a[1] += 1; a[2].append(f"{os.path.basename(fn)}:{r['cyc']}")
for k, (h, x, l) in tot.items(): print(f'{k:5s} hypothesis holds on {h} minimal sets, counterexamples {x}: {l[:4]}')
