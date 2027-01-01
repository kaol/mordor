import json, sys, glob
sys.path.insert(0, '.')
from vrf434 import check
hits = []
for fn in sorted(glob.glob('../bank/s4[23]*.json')):
    try:
        m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
        if not m.get('sigma'): continue
        r = check(m)
    except Exception as e:
        continue
    if not (r.get('Jtop') and r.get('HU0') and r.get('XE_sigma') and r.get('sigma_cycle') and r.get('sigma_edges')): continue
    tag = (r['hd'], r['rows_d'], r['XDR'], r['XD2'], r['HubStage'])
    print(fn.split('/')[-1][:48], 'hd', r['hd'], 'rows_d', r['rows_d'], 'XDR', r['XDR'], 'XD2', r['XD2'], 'HubStage', r['HubStage'], flush=True)
