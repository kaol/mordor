# samples only: anatomy of B for 2-cycles of atom landings (W0 models)
import json, sys, itertools
sys.path.insert(0, '..'); import ks_probe as kp; ss = kp.ss
def run(path):
    ms = json.load(open(path)); ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
        L = ss.Lat(m['sets']); F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
        n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top; phi = F[bot]; Z = {y for y in range(n) if phi[y] == bot}
        def desc(x):
            z = top; s = []
            while z not in s: s.append(z); z = F[x][z]
            return s
        def li(x): return next(j for j, z in enumerate(desc(x)) if h[z] <= 2)
        lam = lambda x: desc(x)[li(x)]
        at = [a for a in range(n) if h[a] == 1 and a in Z]
        fixed = [q for q in at if lam(q) not in Z and phi[lam(q)] == q]
        for c, d in itertools.combinations(at, 2):
            if lam(c) != d or lam(d) != c: continue
            U = desc(c)[li(c) - 1]; V = desc(d)[li(d) - 1]; B = L.meet[U][V]; J = L.join[c][d]
            dB = desc(B)[:li(B) + 1]
            print(path.split('/')[-1][:40], f'c{c} d{d} i{li(c)},{li(d)} U{U}(h{h[U]}) V{V}(h{h[V]}) B{B}(h{h[B]}) J{J}(h{h[J]}) R{"1" if le[J][B] else "2"}',
                  f'descB {[(z, h[z]) for z in dB]} lamB {lam(B)} inZ {lam(B) in Z} phi(lamB) {phi[lam(B)]} fixed {fixed}',
                  f'F(B,U) {F[B][U]} F(B,V) {F[B][V]} F(B,U^V) {F[B][B]} phiU {phi[U]} phiV {phi[V]} uc {[(z,h[z]) for z in desc(c)[:li(c)+1]]} vd {[(z,h[z]) for z in desc(d)[:li(d)+1]]}')
for p in sys.argv[1:]: run(p)
