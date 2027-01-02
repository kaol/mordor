"""brief438 bank replay (no search; size bound = each stored model): evaluate EdgeGfp (EG) and variants on every simple
cycle of the row graph inside the stored S (or the stored sigma), in the world HU_0 + XE (XE on that cycle).
Reports per world: cycles in world, EG failures; and the calibrated mutant EGX (every sigma-edge has a witness)."""
import sys, glob, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib438 import *
def models():
    seen = set()
    for p in sorted(glob.glob('/home/user/mordor/experiments/amalgamation/**/*.json', recursive=True)):
        if '/brief438/' in p and '/cex/' not in p: continue
        try: m = load(p)
        except Exception: continue
        if not isinstance(m, dict) or 'sets' not in m or 'F' not in m or not m.get('S'): continue
        if len(m['sets']) < 28: continue
        key = (json.dumps(m['sets']), json.dumps(m['F']))
        if key in seen: continue
        seen.add(key); yield p, m
if __name__ == '__main__':
    stats = {}
    for p, m in models():
        try:
            L = Lat(m)
            cycs = [list(map(int, [k for k in m['sigma']]))] if m.get('sigma') else None
            if m.get('sigma'):
                sig = {int(k): v for k, v in m['sigma'].items()}; c0 = min(sig); cyc = [c0]; c = sig[c0]
                while c != c0: cyc.append(c); c = sig[c]
                cycs = [cyc]
            else:
                cycs = simple_cycles(L, m['S'], limit=2000)[:200]
        except Exception as ex:
            continue
        for cyc in cycs:
            try: r = analyse(with_sigma(m, cyc))
            except Exception: continue
            if not (r['simple'] and r['edges_ok']): continue
            w = 'HU1' if r['HU1'] else ('HU0XE' if r['HU0'] and r['XE'] else ('HU0' if r['HU0'] else ('XE' if r['XE'] else 'none')))
            br = 'Jtop' if r['Jtop'] else 'Jne'
            eg = EG(r) is not None
            egx = all(EG(dict(r, sig={c: e})) is not None for c, e in r['sig'].items())
            s = stats.setdefault((br, w), [0, 0, 0, set()]); s[0] += 1; s[1] += (not eg); s[2] += (not egx)
            if not eg: s[3].add(p.split('/amalgamation/')[1])
    for k in sorted(stats):
        s = stats[k]; print(k, 'cycles', s[0], 'EG failures', s[1], 'EGX(every edge) failures', s[2], sorted(s[3])[:6])
