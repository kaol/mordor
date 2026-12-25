"""brief390 anat390.py (samples only): run/atom anatomy of stored models. For each minimal successor-closed subset C of the
stored S (or of all rows): cycle labels (atom of each cycle edge or '-' for a change edge), junction rows, J, T_joint,
T_u, region pins, HU0, and per-atom least bounds."""
import sys, json
from lat390 import M, Conf, simple_cycles, minimal_sets
def show(fn, S=None, quiet=False):
    m = M(fn)
    if S is None: S = m.raw.get('S') or m.raw.get('Sfix') or m.raw.get('cycle') or m.raw.get('Z')
    if S is None: print(fn, 'no S'); return
    print(f'== {fn.split("/")[-1]} n {m.n} top {m.top} u {m.u} h(u) {m.h[m.u]} HU0 {m.HU0} S {S}')
    full = Conf(m, S)
    print(f'   S: J {full.J} lines {[full.lines[c] for c in S]} tatoms {full.tatoms} change {full.che} regpins {full.regpins()}')
    for V in minimal_sets(m, S):
        C = Conf(m, sorted(V))
        cyc = [c for c in simple_cycles(m, sorted(V)) if len(c) == len(V)][0]
        lab = [C.lab[(cyc[i], cyc[(i + 1) % len(cyc)])] for i in range(len(cyc))]
        jun = [cyc[i] for i in range(len(cyc)) if lab[i - 1] is not None and lab[i] is not None and lab[i - 1] != lab[i]]
        Tj = C.Tjoint(); Tu = C.Tu()
        print(f'   C {cyc} labels {["-" if x is None else x for x in lab]} junctions {jun} J {C.J} Tjoint {Tj} Tu {Tu} tatoms {C.tatoms}'
              f' chords {len(C.edges) - len(cyc)} regpins {C.regpins()}')
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        try: show(fn)
        except AssertionError as ex: print(fn, 'ASSERT', ex)
