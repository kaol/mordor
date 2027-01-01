import json, sys, glob
sys.path.insert(0, '.')
from vrf435 import check
for fn in sorted(glob.glob('../bank/s4[23]*.json')) + sorted(glob.glob('../direct43[45]/t_*.json')):
    try:
        m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
        if not m.get('sigma'): continue
        r = check(m)
    except Exception:
        continue
    if not (r.get('Jtop') and r.get('HU0') and r.get('XE_sigma') and r.get('sigma_cycle') and r.get('sigma_edges')): continue
    if r['XD2'] != r['XH2'] or r['XH2'] != r['XHP'] or r['XDR'] != r['XDH']:
        print(fn.split('/')[-1][:50], {k: r[k] for k in ('hd', 'rows_d', 'XDR', 'XDH', 'XD2', 'XH2', 'XHP', 'HubStage')}, flush=True)
