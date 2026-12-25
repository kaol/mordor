"""brief390 tri390.py (bank replay, samples only): minimal successor-closed sets C that are change-free with exactly 3
edge atoms (atom triangles). For each: HU0, region pins (heads / carried), J, T_joint, T_u, and whether C satisfies the
hypotheses of TriangleRegion (HU0 + region HT), NC3 (region HT, no world), NCS3 (carried only, no world)."""
import sys, os
from replay390 import analyse
cnt = {}
for fn in sys.argv[1:]:
    try: m, res = analyse(fn)
    except AssertionError: continue
    for r in res:
        C = r['C']; le = m.le; top = m.top
        if C.che: continue
        eat = sorted({t for (c, e, t) in C.tme})
        if len(eat) > 3: continue
        car = lambda c, e, t: any(c in m.E[p] and le[t][p] for p in C.S if p != c)
        pins = r['pins']; hp = [p for p in pins if not car(*p[:3])]; cp = [p for p in pins if car(*p[:3])]
        tags = []
        if not pins and m.HU0: tags.append('TRI-hyp')
        if not pins: tags.append('NC3-hyp')
        if not cp: tags.append('NCS3-hyp')
        bad = r['J'] != top
        for tg in tags:
            a = cnt.setdefault(tg, [0, 0]); a[0] += 1; a[1] += bad
        print(f"{os.path.basename(fn):42s} {r['cyc']} atoms {eat} HU0 {int(m.HU0)} J {r['J']} Tj {r['Tj']} Tu {r['Tu']} top {top} head-pins {[p[:3] for p in hp]} carried-pins {[p[:3] for p in cp]} {tags}")
for k, (h, b) in cnt.items(): print(f'{k}: {h} change-free <=3-atom minimal sets, J != top on {b}')
