"""§320: exhaustive check of the ABSTRACT SelfExist claim over n colours (all set systems).
Each colour c has a nonempty set K(c) of colours (those below its landing).
  CG:   K(c) contains a colour other than c.
  LIN:  if |K(c)|, |K(c')| >= 2 then K(c) = K(c') or |K(c) & K(c')| <= 1   (height-2 landings: two lines share <= 1 point)
  NOKB: e in K(c) => K(c) & K(e) nonempty                                    (no bad pair is a K-edge)
  BAD:  some c, c' with K(c) & K(c') empty                                    (hint fails)
  NOSELF: c not in K(c) for every c
Question: is NOSELF compatible with CG, LIN, NOKB, BAD?  Prints every solution (up to n)."""
import itertools, sys
N = int(sys.argv[1])
cols = range(N)
subsets = [frozenset(s) for r in range(1, N + 1) for s in itertools.combinations(cols, r)]
def ok_pair(Kc, Kd):
    if len(Kc) >= 2 and len(Kd) >= 2 and Kc != Kd and len(Kc & Kd) >= 2: return False
    return True
sols = 0
def rec(i, K):
    global sols
    if i == N:
        if not any(not (K[a] & K[b]) for a, b in itertools.combinations(cols, 2)): return
        for c in cols:
            for e in K[c]:
                if not (K[c] & K[e]): return
        sols += 1
        if sols <= 5: print('solution', [sorted(k) for k in K])
        return
    for S in subsets:
        if i in S or not (S - {i}): continue          # NOSELF and CG
        if not all(ok_pair(S, K[j]) for j in range(i)): continue
        rec(i + 1, K + [S])
rec(0, [])
print('N', N, 'solutions with no self-colour:', sols)
