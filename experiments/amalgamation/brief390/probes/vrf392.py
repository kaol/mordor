"""brief390 vrf392.py: independent brute-force check (lat390: own lattice code from the bitmask sets, no shared code with
separator_stages or the testers) of a stored k = 2 model on its S (or on S given as argv[2] = 'a,b,c').
Prints: HU0, rows, S successor-closed, J, T_u, T_joint, trace atoms, change edges, trace-meet edges with carried flag
(AI: some S-edge p -> c with t <= p) and region pins, HO (hinge output at every F_t-prefixed T >= lam_c v lam_e),
JDu / JDR (pins on the F_t-descent from T_joint, anywhere / inside a t-region), HB (all edges / change edges), and the
verdict of each candidate hypothesis on this S."""
import sys, json
from lat390 import M, Conf
def check(fn, S=None, which=0):
    raw = json.load(open(fn)); raw = raw[which] if isinstance(raw, list) else raw
    m = M(raw)
    if S is None: S = raw.get('S')
    C = Conf(m, S)
    n = m.n; le = m.le; F = m.F
    Tu = C.Tu(); Tj = C.Tjoint()
    car = lambda c, e, t: any(c in m.E[p] and p in C.S and le[t][p] for p in C.S if p != c)
    pins = {}
    for (c, e, t) in C.tme: pins[(c, e, t)] = [B for B in C.region(c, e, t) if m.pin(t, B)]
    HO = all(le[e][m.jn[F[t][T]][t]] for (c, e, t) in C.tme for T in range(n)
             if le[m.jn[C.lines[c]][C.lines[e]]][T] and le[F[t][T]][T])
    regs = {}
    for (c, e, t) in C.tme: regs.setdefault(t, set()).update(C.region(c, e, t))
    jdu = []; jdr = []
    for t in C.tatoms:
        for B in m.desc(t, Tj):
            if m.high(B) and le[t][B] and m.pin(t, B):
                jdu.append((t, B))
                if B in regs.get(t, ()): jdr.append((t, B))
    def hb(c, e): return all(m.mt[e][F[0][T]] != 0 for T in range(n) if le[m.jn[C.lines[c]][C.lines[e]]][T] and le[F[0][T]][T])
    HBall = all(hb(c, e) for (c, e) in C.edges); HBche = all(hb(c, e) for (c, e) in C.che)
    allpins = [(c, e, t, B) for (c, e, t), bs in pins.items() for B in bs]
    carpins = [(c, e, t, B) for (c, e, t, B) in allpins if car(c, e, t)]
    print(f'file {fn.split("/")[-1]} n {n} top {m.top} HU0 {m.HU0} u {m.u} h(u) {m.h[m.u]} S {S}')
    print(f'  lines {[C.lines[c] for c in S]} J {C.J} T_u {Tu} T_joint {Tj} trace atoms {C.tatoms}')
    print(f'  change edges {C.che}')
    print(f'  trace-meet edges (c,e,t,carried,pins): {[(c, e, t, int(car(c, e, t)), pins[(c, e, t)]) for (c, e, t) in C.tme]}')
    print(f'  HO {HO} JDu-pins {jdu} JDR-pins {jdr} HB(all) {HBall} HB(change) {HBche}')
    out = dict(HU0=m.HU0, Jtop=C.J == m.top, Tutop=Tu == m.top, Tjtop=Tj == m.top, region=not allpins, carried=not carpins,
               nochange=not C.che, HO=HO, JDu=not jdu, JDR=not jdr, HBall=HBall, HBche=HBche)
    print('  ' + ' '.join(f'{k}={int(v)}' for k, v in out.items()))
    print(f'  JTMU hyp {int(out["HU0"] and out["region"])} | RGS hyp {int(out["HU0"] and out["carried"])} | RGSH counterexample (HU0, carried clean, T_u<top) {int(out["HU0"] and out["carried"] and not out["Tutop"])}'
          f' | RGS counterexample (J<top) {int(out["HU0"] and out["carried"] and not out["Jtop"])} | HGL counterexample (HU0, HO, J<top) {int(out["HU0"] and HO and not out["Jtop"])}'
          f' | NCR counterexample (no change, region, J<top) {int(out["nochange"] and out["region"] and not out["Jtop"])} | NCS counterexample {int(out["nochange"] and out["carried"] and not out["Jtop"])}'
          f' | HBC counterexample (HB at change edges, region, J<top) {int(HBche and out["region"] and not out["Jtop"])} | RDJ counterexample (HU0, HO, JDR, T_joint<top) {int(out["HU0"] and HO and not jdr and not out["Tjtop"])}')
    return out
if __name__ == '__main__':
    fn = sys.argv[1]; S = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 and sys.argv[2] != '-' else None
    which = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    check(fn, S, which)
