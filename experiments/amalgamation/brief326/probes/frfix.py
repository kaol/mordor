"""brief run 31: FrontierFix / FrontierCert replay (definitional, no SAT; samples only).
For each model and each bad pair (c, c') (and separately each K-edge bad pair):
  frontier(c,c') = {lambda(c), lambda(c')} U {u_j ^ v_k low : 1<=j<i(c), 1<=k<i(c'), u_j, v_k high, both index parents high}
  FF  : some mu-fixed atom lies below some frontier element
  FC  : some frontier element m in Z (m != bot) exits (lambda(m) not in Z) with exit colour phi(lambda(m)) <= m  [Cert1 row]
        or an endpoint colour is mu-fixed
  FL  : some mu-fixed atom is a LINK: phi(Y) for a high frontier corner Y (Y = u_j ^ v_k high with both index children low)
Usage: python3 frfix.py FILE...   prints per model: W0, NoFix, #bad, #Kbad, FF/FC/FL failures."""
import sys, itertools; sys.path.insert(0, sys.path[0]); from kan import analyse, load
import bank
def frontier(A, c, d):
    L = A['L']; h, lam = A['h'], A['lam']; u, w = A['desc'](c), A['desc'](d)
    I = next(j for j, y in enumerate(u) if h[y] <= 2); J = next(j for j, y in enumerate(w) if h[y] <= 2)
    fr, links = {lam[c], lam[d]}, set()
    for j in range(0, I):
        for k in range(0, J):
            z = L.meet[u[j]][w[k]]
            if j >= 1 and k >= 1 and h[z] <= 2 and h[L.meet[u[j-1]][w[k]]] > 2 and h[L.meet[u[j]][w[k-1]]] > 2: fr.add(z)
            if h[z] > 2 and h[L.meet[u[j+1]][w[k]]] <= 2 and h[L.meet[u[j]][w[k+1]]] <= 2: links.add(A['phi'][z])
    return fr, links
def run(paths, only_fail=False):
    tot = dict(models=0, pairs=0, kpairs=0, FF=0, FC=0, FL=0, kFF=0, kFC=0, kFL=0)
    for p in paths:
        for k, m in enumerate(load(p)):
            A = analyse(m['sets'], m['F']); w0 = bank.M(m['sets'], m['F']).w0
            if not A['bad'] or A['nofix']: continue
            le, phi, lam, Z, h = A['le'], A['phi'], A['lam'], A['Z'], A['h']
            fixed = set(A['fixed']); tot['models'] += 1; out = []
            kb = {frozenset(e) for e in A['badk']}
            for P in A['bad']:
                c, d = sorted(P); fr, links = frontier(A, c, d)
                FF = any(le[q][z] for q in fixed for z in fr)
                FC = any(z in Z and z != A['bot'] and lam[z] is not None and lam[z] not in Z and le[phi[lam[z]]][z] for z in fr) or bool(fixed & {c, d})
                FL = bool(fixed & links)
                isk = P in kb; tot['pairs'] += 1; tot['kpairs'] += isk
                for nm_, v_ in (('FF', FF), ('FC', FC), ('FL', FL)):
                    tot[nm_] += (not v_); tot['k' + nm_] += isk and not v_
                out.append(f"({c},{d}){'K' if isk else ''}:fr{sorted(fr)} links{sorted(links)} FF{int(FF)} FC{int(FC)} FL{int(FL)}")
            print(f"{p.split('/')[-1]}#{k} n={A['n']} H={A['L'].height} W0={w0} fixed={sorted(fixed)} lam={ {c: lam[c] for c in A['cols']} } :: " + ' '.join(out))
    print('TOTAL (failures counted; k* = among K-edge bad pairs)', tot)
if __name__ == '__main__': run(sys.argv[1:])
