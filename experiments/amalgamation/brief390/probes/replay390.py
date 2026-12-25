"""brief390 replay390.py (bank replay; samples, never evidence): for every stored k = 2 model, every minimal successor-closed
row set C (a simple cycle all of whose cycles are Hamiltonian; WLOG for RegionJoinTop since the hypothesis restricts and J,
T_joint, T_u are monotone in S): HU0, J, T_joint, T_u, labels, region pins, and candidate columns."""
import sys, json, glob, os
from lat390 import M, Conf, simple_cycles, minimal_sets
def all_minimal(m):
    cyc = simple_cycles(m, m.rows); sets = {}
    for c in cyc: sets.setdefault(frozenset(c), c)
    ok = {V: c for V, c in sets.items() if all(any(e in V for e in m.E[x]) for x in V)}
    out = []
    for V, c in ok.items():
        if not any(W < V for W in ok): out.append((V, [x for x in sets.values() if frozenset(x) == V and len(x) == len(V)][0]))
    return out
def analyse(fn):
    m = M(fn); res = []
    for V, cyc in all_minimal(m):
        C = Conf(m, sorted(V))
        lab = [C.lab[(cyc[i], cyc[(i + 1) % len(cyc)])] for i in range(len(cyc))]
        res.append(dict(cyc=cyc, lab=lab, J=C.J, Tj=C.Tjoint(), Tu=C.Tu(), pins=C.regpins(), tat=C.tatoms, C=C))
    return m, res
if __name__ == '__main__':
    files = sys.argv[1:]
    for fn in files:
        try: m, res = analyse(fn)
        except AssertionError as ex: print(os.path.basename(fn), 'ASSERT', ex); continue
        print(f'== {os.path.basename(fn)} n {m.n} top {m.top} u {m.u} h(u) {m.h[m.u]} HU0 {m.HU0} rows {len(m.rows)} minimal sets {len(res)}')
        for r in res:
            lab = ''.join('-' if x is None else '*' for x in r['lab'])
            tag = []
            if not r['pins']: tag.append('HYP')
            if r['J'] != m.top: tag.append('J<T')
            if r['Tj'] != m.top: tag.append('Tj<T')
            if r['Tu'] != m.top: tag.append('Tu<T')
            if r['J'] != m.top or not r['pins']:
                print(f"  {r['cyc']} lab {['-' if x is None else x for x in r['lab']]} J {r['J']} Tj {r['Tj']} Tu {r['Tu']} tat {r['tat']} pins {r['pins'][:6]}{'...' if len(r['pins'])>6 else ''} {' '.join(tag)}")
