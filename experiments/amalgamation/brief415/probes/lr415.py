"""brief415 lr415.py: brute-force evaluator (on m415, independent of the encodings) for the LowReach family.
F#(x,y) = meet{ d_{i+1}(q) : q in S, i < m_q, x <= q, y <= d_i(q) } built from the S-descents of the model.
Low item (p,c,t): an item with some T, lam_p v lam_c <= T <= J, F#(t,T) <= T (then T is F_t-prefixed for every F <= F#).
Closure from a start element z0 (steps; each is sound for z = b_F(J) when F <= F# has the same descents and HO):
  S1: item (p,c,t) low, t <= z  ==>  z := z v c
  S2: q in S, q <= z, a descent point d_i(q) (i < m_q) with d_i(q) <= J  ==>  z := z v d_{i+1}(q)
LowReach (EY form): some height-4 y <= J such that from EVERY atom a <= F#(bot,y) the closure reaches every row of S.
LowReach (ALL form): for EVERY choice of atoms a_y <= F#(bot,y) (y over the height->=4 elements <= J) the closure from
  the join of the chosen atoms reaches every row.  EY => ALL.  Either, with HU_0 and HO for F, gives J <= b_F(J)."""
import itertools
from m415 import *

def fsharp(M):
    L = M.L; n = L.n
    data = []
    for q in M.S:
        ch = M.desc(q)
        for i in range(len(ch) - 1): data.append((q, ch[i], ch[i + 1]))
    G = [[None] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            r = L.top
            for (q, d, v) in data:
                if L.le[x][q] and L.le[y][d]: r = L.M[r][v]
            G[x][y] = r
    return G, data

class LR:
    def __init__(self, M):
        self.M = M; L = self.L = M.L
        self.G, self.data = fsharp(M)
        self.J = M.Jv()
        self.items = M.items()
        self.low = {}
        for (p, c, t) in self.items:
            A = M.A(p, c)
            self.low[(p, c, t)] = any(L.le[A][T] and L.le[T][self.J] and L.le[self.G[t][T]][T] for T in range(L.n))
    def close(self, z0, use_s2=True, low_only=True):
        L = self.L; M = self.M; z = z0; ch = True
        while ch:
            ch = False
            for (p, c, t) in self.items:
                if (self.low[(p, c, t)] or not low_only) and L.le[t][z] and not L.le[c][z]: z = L.J[z][c]; ch = True
            if use_s2:
                for (q, d, v) in self.data:
                    if L.le[q][z] and L.le[d][self.J] and not L.le[v][z]: z = L.J[z][v]; ch = True
        return z
    def covers(self, z): return all(self.L.le[c][z] for c in self.M.S)
    def ys(self): L = self.L; return [y for y in range(L.n) if L.h[y] >= 4 and L.le[y][self.J]]
    def ey(self, **kw):
        L = self.L
        for y in self.ys():
            ats = L.atoms_below(self.G[L.bot][y])
            if ats and all(self.covers(self.close(a, **kw)) for a in ats): return y
        return None
    def allform(self, **kw):
        L = self.L
        fam = [frozenset(L.atoms_below(self.G[L.bot][y])) for y in self.ys()]
        if any(not f for f in fam): return None   # HU_0 fails for F#
        fam = sorted(set(fam), key=len)
        # minimal hitting sets by brute force over atom subsets
        ats = sorted(set().union(*fam)) if fam else []
        bad = []
        for r in range(1, len(ats) + 1):
            for H in itertools.combinations(ats, r):
                Hs = set(H)
                if all(f & Hs for f in fam) and not any(set(b) <= Hs for b in bad):
                    z = L.joinall(H)
                    if not self.covers(self.close(z, **kw)): bad.append(H)
        return bad   # empty list = ALL form holds

def _member(R, z, mode):
    """z in the LowReach class: (i) an atom of F#(bot,y) below z for every high y <= J; (ii) item step per mode
    ('low': some T in [A,J] with F#(t,T) <= T; 'z': with z ^ F#(t,T) <= T; 'none': no item step); (iii) descent step."""
    L = R.L; M = R.M; G = R.G; J = R.J
    for y in R.ys():
        if not any(L.le[a][z] for a in L.atoms_below(G[L.bot][y])): return False
    if mode != 'none':
        for (p, c, t) in R.items:
            if not L.le[t][z] or L.le[c][z]: continue
            A = M.A(p, c)
            for T in range(L.n):
                if L.le[A][T] and L.le[T][J]:
                    g = G[t][T] if mode == 'low' else L.M[z][G[t][T]]
                    if L.le[g][T]: return False
    for (q, d, v) in R.data:
        if L.le[q][z] and L.le[d][J] and not L.le[v][z]: return False
    return True

def violators(self, mode):
    """all z with J !<= z in the class (brute force over the elements of L)."""
    L = self.L
    return [z for z in range(L.n) if not L.le[self.J][z] and _member(self, z, mode)]
LR.violators = violators

def ht_ok(R, z, s, upto_J=True):
    """(a) at s: for every high B with s <= B (<= J if upto_J): z ^ F#(s,B) !<= s."""
    L = R.L; G = R.G
    return all(not L.le[L.M[z][G[s][B]]][s] for B in range(L.n) if L.h[B] >= 4 and L.le[s][B] and (not upto_J or L.le[B][R.J]))

def member_ht(R, z, mode='low'):
    """ReachHT: (a) at bot and at every edge-meet atom below z (columns B <= J); item step per mode; descent step."""
    L = R.L
    eat = sorted({t for (p, c, t) in R.items})
    if not ht_ok(R, z, L.bot): return False
    if not all(ht_ok(R, z, t) for t in eat if L.le[t][z]): return False
    return _member_nostart(R, z, mode)

def _member_nostart(R, z, mode):
    L = R.L; M = R.M; G = R.G; J = R.J
    if mode != 'none':
        for (p, c, t) in R.items:
            if not L.le[t][z] or L.le[c][z]: continue
            A = M.A(p, c)
            for T in range(L.n):
                if L.le[A][T] and L.le[T][J]:
                    g = G[t][T] if mode == 'low' else L.M[z][G[t][T]]
                    if L.le[g][T]: return False
    for (q, d, v) in R.data:
        if L.le[q][z] and L.le[d][J] and not L.le[v][z]: return False
    return True

def violators_ht(self, mode='low'):
    L = self.L
    return [z for z in range(L.n) if not L.le[self.J][z] and member_ht(self, z, mode)]
LR.violators_ht = violators_ht

def world_htj(R):
    """HT at every edge-meet atom on the columns B with t <= B <= J, for F# (the search world of ReachHT)."""
    L = R.L; G = R.G
    eat = sorted({t for (p, c, t) in R.items})
    return [(t, B) for t in eat for B in range(L.n) if L.h[B] >= 4 and L.le[t][B] and L.le[B][R.J] and L.le[G[t][B]][t]]
