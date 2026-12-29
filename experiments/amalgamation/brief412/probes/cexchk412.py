"""brief412 counterexample checker (brute force, from the statements; uses lm412/dd412 only, no encoder code).
For each cex/*.json (keys sets, F, k, S): lattice axioms of the set family (meet-closed, has top), monotonicity of F,
rows of height 2, S successor-closed / closed, J != top, HU_0, HO (output at every F_t-prefixed T >= lam_p v lam_c), and
the statements AllLow, PJ, JOut, BJ, EdgeCross, RowCross, AtomPJ, with the failing items listed.
Also, where verdict410/vrf410.py is present, its independent check (written for brief run 62) on the same model.
Usage: PYTHONPATH=brief412/probes python3 cexchk412.py FILE..."""
import sys, json, os
from lm412 import Mod, load
import dd412

def mono(M):
    Lt = M.L; n = M.n; F = M.F
    return all(Lt.le[F[x][y]][F[x2][y2]] for x in range(n) for x2 in range(n) if Lt.le[x][x2]
               for y in range(n) for y2 in range(n) if Lt.le[y][y2])

def check(fn):
    d = load(fn); M = Mod(d); Lt = M.L; J = M.J()
    sets = d['sets']; S0 = set(sets)
    out = dict(file=os.path.basename(fn), n=M.n, height=Lt.h[Lt.top], meet_closed=all((a & b) in S0 for a in sets for b in sets),
               distributive=Lt.distributive() if M.n <= 60 else None, mono=mono(M), S=M.S,
               rows_h2=all(Lt.h[q] == 2 for q in M.S), cycle=M.cycle_ok(), closed=M.closed(), J=J, top=Lt.top,
               HU0=M.HU0(), HO=M.HO(), AllLow=M.AllLow(), PJ=M.PJ(), JOut=M.JOut(), BJ=M.BJ(),
               EdgeCross_bad=dd412.edgecross_bad(M), RowCross=dd412.rowcross(M), AtomPJ=dd412.atompj(M), RowFloor_bad=dd412.rowfloor_bad(M), PHub_bad=dd412.phub_bad(M))
    out['AllLow_bad'] = [(p, c, t, U) for (p, c, t, U) in M.items() if not Lt.le[U][J]]
    return out

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    v410 = os.path.join(here, '..', '..', 'verdict410')
    for fn in sys.argv[1:]:
        print(check(fn))
        if os.path.exists(os.path.join(v410, 'vrf410.py')):
            cwd = os.getcwd(); os.chdir(v410); sys.path.insert(0, v410)
            from vrf410 import check as c410
            m = json.load(open(os.path.join(cwd, fn) if not os.path.isabs(fn) else fn))
            r = c410(m, m['S'])
            print('  vrf410:', {k: r[k] for k in ('n', 'J', 'top', 'HU0', 'closed', 'HO_fail', 'AllLow_fail', 'JOut_fail', 'PJ', 'distributive')})
            os.chdir(cwd)
