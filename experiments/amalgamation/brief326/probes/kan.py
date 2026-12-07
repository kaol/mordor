"""brief run 31: definitional analyser (no SAT).  For a model {sets, F} compute, from the definitions only:
phi = F(bot, .), Z, colours (atoms of Z that are phi-values), lambda (first element of height <= 2 on row x's descent
from top), K(c) = colours below lambda(c), K-edges c -> c' (c' in K(c)), bad pairs (K(c) & K(c') empty), world flags
(W0 via bank.M.w0: a(bot)=bot, R2 tight, top not in R2, n1), NoFix, star landings, self-colours.
Usage: python3 kan.py FILE.json [FILE.json ...]   (each file: one model dict or a list of them)"""
import sys, os, json, itertools
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import tight_probe as tp
ss = tp.ss

def analyse(sets, F):
    L = ss.Lat(sets); n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Z = {y for y in range(n) if phi[y] == bot}
    def desc(x):
        s = [top]
        while F[x][s[-1]] not in s: s.append(F[x][s[-1]])
        return s
    def lam(x):
        d = desc(x); return next((y for y in d if h[y] <= 2), None)
    atoms = [a for a in range(n) if h[a] == 1]; hi = [y for y in range(n) if h[y] > 2]
    cols = [a for a in atoms if a in Z and any(phi[w] == a for w in range(n))]
    hcs = {t for t in atoms if any(phi[X] == t for X in hi)}
    lm = {x: lam(x) for x in range(n)}
    K = {c: {d for d in cols if lm[c] is not None and le[d][lm[c]]} for c in cols}
    bad = {frozenset((c, d)) for c, d in itertools.combinations(cols, 2) if not (K[c] & K[d])}
    kedges = [(c, d) for c in cols for d in K[c] if d != c]
    badk = [(c, d) for (c, d) in kedges if frozenset((c, d)) in bad]
    nofix = not any(h[q] == 1 and lm[q] is not None and lm[q] not in Z and phi[lm[q]] == q for q in Z)
    fixed = [q for q in Z if h[q] == 1 and lm[q] is not None and lm[q] not in Z and phi[lm[q]] == q]
    def star(m):
        S_ = [q for q in atoms if le[q][m] and lm[q] == m]
        return bool(S_) and all(any(le[q][lm[t]] for q in S_) for t in hcs if le[t][m] and t not in S_ and lm[t] is not None)
    stars = [m for m in Z if h[m] == 2 and star(m)]
    selfc = [c for c in cols if lm[c] is not None and le[c][lm[c]]]
    dp = lambda m: lm[m] is not None and not le[lm[m]][m]
    return dict(L=L, n=n, le=le, h=h, bot=bot, top=top, phi=phi, Z=Z, cols=cols, lam=lm, K=K, bad=bad, kedges=kedges,
                badk=badk, nofix=nofix, fixed=fixed, stars=stars, selfc=selfc, dp=dp, desc=desc, hcs=hcs, atoms=atoms)

def load(path):
    M = json.load(open(path)); return M if isinstance(M, list) else [M]

if __name__ == '__main__':
    import bank
    for p in sys.argv[1:]:
        for k, m in enumerate(load(p)):
            A = analyse(m['sets'], m['F']); w0 = bank.M(m['sets'], m['F']).w0
            print(f"{os.path.basename(p)}#{k}: n={A['n']} H={A['L'].height} W0={w0} NoFix={A['nofix']} fixed={A['fixed']} cols={A['cols']} "
                  f"lam={{{', '.join(f'{c}:{A['lam'][c]}' for c in A['cols'])}}} badK={A['badk']} nbad={len(A['bad'])} stars={A['stars']} self={A['selfc']}")
