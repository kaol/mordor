"""brief433: collect stored models (bank + rounds 423-432 run dirs) that carry a chosen cycle sigma, are lattices of
>= 72 elements, and have a single simple cycle of real row-graph edges with J_C = top (lib433.cycle_info).
Writes runs/stored433.json = list of [path, world tags]. Dedups by (sets, F, sigma) hash."""
import json, glob, hashlib, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib433 import Lat, cycle_info, analyse
base = '/home/user/mordor/experiments/amalgamation/'
dirs = ['bank'] + ['brief423', 'verdict423', 'brief425', 'verdict425', 'direct426', 'direct427', 'brief428', 'direct429',
                   'direct430', 'brief431', 'verdict431', 'direct432']
seen = {}; out = []
for d in dirs:
    for p in sorted(glob.glob(base + d + '/**/*.json', recursive=True)):
        try:
            m = json.load(open(p))
        except Exception:
            continue
        m = m[0] if isinstance(m, list) and m else m
        if not isinstance(m, dict) or 'sets' not in m or 'F' not in m or not m.get('sigma') or not m.get('S'):
            continue
        if len(m['sets']) < 72:
            continue
        key = hashlib.md5(json.dumps([m['sets'], m['F'], sorted(m['sigma'].items())]).encode()).hexdigest()
        if key in seen:
            continue
        seen[key] = p
        try:
            r = analyse(m)
        except Exception as e:
            print('skip', p, e); continue
        ci = r['ci']
        if not (ci['one_cycle'] and ci['edges_ok'] and ci['Jtop'] and ci['eatoms_atoms']):
            continue
        out.append(dict(path=p[len(base):], n=len(m['sets']), HU0=r['HU0'], HU1=r['HU1'], XE=r['XE'], XDA=r['XDA'],
                        u_R2=r['u_R2'], R3tight=r['R3tight']))
json.dump(out, open(base + 'brief433/runs/stored433.json', 'w'), indent=0)
print(len(out), 'models;', 'world HU0+XE+XDA:', sum(1 for o in out if o['HU0'] and o['XE'] and o['XDA']),
      'HU1:', sum(1 for o in out if o['HU1']), 'HU0+XE:', sum(1 for o in out if o['HU0'] and o['XE']),
      'HU0+XE, u notin R2:', sum(1 for o in out if o['HU0'] and o['XE'] and not o['u_R2']))
