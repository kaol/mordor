"""brief380 bankreplay380.py (run R1: exact replay on fixed banked models; a for-all statement failing in a banked model
is refuted exactly, a statement holding on the bank is NOT supported by it). Uses vrf380.check (independent brute force).
Per banked model with a cycle: HU flags, BareIsolation(2) (max consecutive bare edges on a simple cycle < 2), the
every-edge mutant (no bare edge on any simple cycle), EdgeJoinBridge(2), HighFull(k) (non-full x < ⊤ of height >= k+2)
and its shifted mutant (height >= k+1), EJF / EJFl at any k."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief380/probes'); import vrf380
B = '/home/user/mordor/experiments/amalgamation/bank/'
for ent in json.load(open(B + 'index.json')):
    m = json.load(open(B + ent['file'])); m = m if isinstance(m, dict) else next((x for x in m if isinstance(x, dict) and 'F' in x), None)
    if not m or 'F' not in m or 'k' not in m: continue
    try: o = vrf380.check(m)
    except AssertionError as ex: print(ent['file'], 'skip', ex); continue
    if not o['ncycles']: continue
    k = o['k']; hu = int(o['HU'][k - 1])
    s = f"{ent['file'][:40]:40} k={k} HU_{{k-1}}={hu} cycles={o['ncycles']:3} shortest={o['shortest']} bTop=⊤:{int(o['bTop_is_top'])} "
    if k == 2:
        s += f"maxConsecBare={o['max_consecutive_bare']} BI_fails={int(o['BareIsolation_fails'])} everyEdge_fails={int(o['everyedge_fails'])} EJB_fails={int(o['EJB_fails'])} "
    s += f"HighFull_fails={int(bool(o['nonfull_ge_k2']))} HF1_fails={int(o['nonfull_ge_k1'] > 0)} EJF_fails={int(o['EJF_fails'])} EJFl_fails={int(o['EJFl_fails'])}"
    print(s, flush=True)
