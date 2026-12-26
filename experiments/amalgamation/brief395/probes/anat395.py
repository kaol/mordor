"""brief395 anat395.py: anatomy of stored triangle models (samples; not evidence)."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief395/probes')
from lat395 import World, load
for path in sys.argv[1:]:
    for m in load(path):
        if m.get('S') is None: continue
        W = World(m); L = W.L; F = W.F; h = L.h; le = L.le
        I = W.analyse()
        S = I['S']; lam = I['lam']
        print('==', path.split('/')[-1], 'n', L.n, 'h(top)', h[L.top], 'u', W.u, 'h(u)', h[W.u])
        # cycle order
        c0 = S[0]; cyc = [c0]
        while True:
            nx = I['succ'][cyc[-1]][0]
            if nx == c0: break
            cyc.append(nx)
        print(' cycle', cyc, 'min1', I['min1'], 'change', I['change'], 'edge atoms', I['eat'])
        print(' J', I['J'], 'h(J)', h[I['J']], 'Pi', I['Pi'], 'h(Pi)', h[I['Pi']])
        for c in cyc:
            ats = [t for t in I['eat'] if le[t][c]]
            print(f'  row {c} atoms {ats} line {lam[c]}')
        for ed in I['edges']:
            print(f"  edge ({ed['c']},{ed['e']},{ed['t']}) {'carried' if ed['carried'] else 'HEAD'} U {ed['U']} h(U) {h[ed['U']]} pins {ed['pins']}")
        Jv = I['J']; Pi = I['Pi']
        for t, a in I['atoms'].items():
            print(f"  atom {t}: J_t {a['Jt']} Q {a['Q']} D {a['D']} F(t,J) {a['FJ']} h {h[a['FJ']]} Jpref {a['Jpref']} FJcap {a['FJcap']} cleanCarried {a['clean_carried']} cleanAll {a['clean_all']} FJ<=Pi {le[a['FJ']][Pi]}")
        # cross values
        for t in I['eat']:
            print(f"   F({t},.) on Pi {F[t][Pi]}, on J {F[t][Jv]}, on lines", {lam[c]: F[t][lam[c]] for c in cyc})
        print('   F(0,J)', F[0][Jv], 'F(0,Pi)', F[0][Pi], 'F(Pi,J)', F[Pi][Jv], 'F(Pi,Pi)', F[Pi][Pi])
        js = [c for c in cyc if sum(le[t][c] for t in I['eat']) >= 2]
        for j in js:
            print(f"   junction {j}: F(j,J) {F[j][Jv]} h {h[F[j][Jv]]} F(j,Pi) {F[j][Pi]}")
