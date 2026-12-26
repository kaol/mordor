"""brief395 lat395.py: independent lattice + triangle-world code, written from the statements in brief395/brief.md §3.
Elements are the closure-system sets (bitmasks); x <= y iff set(x) subset set(y); meet = intersection; join = least set
containing the union; height = length of a longest chain from bottom. Nothing is imported from the solvers or from
separator_stages / lat393."""
import json


class Lattice:
    def __init__(self, sets):
        self.sets = list(sets)
        n = self.n = len(sets)
        ix = {s: i for i, s in enumerate(sets)}
        self.le = [[(sets[i] | sets[j]) == sets[j] for j in range(n)] for i in range(n)]
        self.meet = [[ix[sets[i] & sets[j]] for j in range(n)] for i in range(n)]
        pc = [bin(s).count('1') for s in sets]
        self.join = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                u = sets[i] | sets[j]
                best = None
                for t in range(n):
                    if (u | sets[t]) == sets[t] and (best is None or pc[t] < pc[best]):
                        best = t
                self.join[i][j] = best
        bots = [i for i in range(n) if all(self.le[i][j] for j in range(n))]
        tops = [i for i in range(n) if all(self.le[j][i] for j in range(n))]
        assert len(bots) == 1 and len(tops) == 1
        self.bot, self.top = bots[0], tops[0]
        order = sorted(range(n), key=lambda i: pc[i])
        h = [0] * n
        for j in order:
            h[j] = max([h[i] + 1 for i in range(n) if i != j and self.le[i][j]] or [0])
        # longest chain: h[j] = 1 + max over strictly-below i (pc order guarantees h[i] final)
        self.h = h

    def J(self, *xs):
        r = self.bot
        for x in xs:
            r = self.join[r][x]
        return r


class World:
    """Triangle-world anatomy of a model (sets, F, k, S)."""

    def __init__(self, m):
        self.m = m
        L = self.L = Lattice(m['sets'])
        self.F = m['F']
        self.k = m['k']
        n = L.n
        F = self.F
        k = self.k
        h, le = L.h, L.le
        for x in range(n):
            for x2 in range(n):
                if le[x][x2]:
                    for y in range(n):
                        assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'F not monotone'
        self.u = F[L.bot][L.top]
        self.S = sorted(m['S']) if m.get('S') is not None else None

    def lam(self, c):
        x = self.L.top
        while self.L.h[x] > self.k + 1:
            x = self.F[c][x]
        return x

    def lpb(self, t, lo):
        """least F_t-prefixed element above lo"""
        L, F = self.L, self.F
        x = L.top
        for T in range(L.n):
            if L.le[lo][T] and L.le[F[t][T]][T]:
                x = L.meet[x][T]
        assert L.le[lo][x] and L.le[F[t][x]][x]
        return x

    def analyse(self, S=None):
        L, F, k = self.L, self.F, self.k
        h, le = L.h, L.le
        S = sorted(S if S is not None else self.S)
        lam = {c: self.lam(c) for c in S}
        for c in S:
            assert h[c] == k and le[c][lam[c]] and c != lam[c], ('not a row', c)
        E = [(c, e) for c in S for e in S if e != c and le[e][lam[c]] and lam[e] != lam[c]]
        succ = {c: [e for (a, e) in E if a == c] for c in S}
        pred = {c: [a for (a, e) in E if e == c] for c in S}
        assert all(succ[c] for c in S), 'S has a row without S-successor'
        min1 = all(len(succ[c]) == 1 for c in S) and all(pred[c] for c in S)
        u = self.u
        atoms_u = [t for t in range(L.n) if h[t] == 1 and le[t][u]]
        tme = [(c, e, t) for (c, e) in E for t in atoms_u if le[t][c] and le[t][e]]
        change = [(c, e) for (c, e) in E if not any(le[t][c] and le[t][e] for t in atoms_u)]
        eat = sorted({t for (_, _, t) in tme})
        Jall = L.J(*[lam[c] for c in S])
        Pi = L.J(*eat)
        info = dict(S=S, lam=lam, E=E, succ=succ, pred=pred, min1=min1, tme=tme, change=change, eat=eat,
                    J=Jall, Pi=Pi)
        edges = []
        for (c, e, t) in tme:
            carried = any(le[t][p] and (p, c) in E for p in S)
            U = self.lpb(t, L.join[lam[c]][lam[e]])
            pins = [B for B in range(L.n) if h[B] >= k + 2 and le[lam[c]][B] and le[B][U] and le[F[t][B]][t]]
            edges.append(dict(c=c, e=e, t=t, carried=carried, U=U, pins=pins))
        info['edges'] = edges
        atoms = {}
        for t in eat:
            Jt = L.J(*[lam[q] for q in S if le[t][q]])
            Q = self.lpb(t, Jt)
            FJ = F[t][Jall]
            pref = le[FJ][Jall]
            atoms[t] = dict(Jt=Jt, Q=Q, D=L.join[F[t][Q]][t], FJ=FJ, Jpref=pref,
                            FJcap=h[L.J(FJ, t, Pi)] <= k + 1,
                            clean_carried=all(not ed['pins'] for ed in edges if ed['t'] == t and ed['carried']),
                            clean_all=all(not ed['pins'] for ed in edges if ed['t'] == t))
        info['atoms'] = atoms
        return info


def load(path):
    ms = json.load(open(path))
    return ms if isinstance(ms, list) else [ms]
