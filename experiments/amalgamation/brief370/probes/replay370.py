"""brief370 bank replay (no search). For every stored model and every element t with h t <= k-1 such that the rows
above t still carry a cycle (core of the nodes >= t nonempty), report the gap g = k - h t and whether
  WB(t):  HT-up at t over the WIDE band  (no y >= t with h y >= h t + 3 and F(t,y) <= t)
  HB(t):  HT-up at t over the high band  (no y >= t with h y >= k + 2  and F(t,y) <= t)
  GT(t):  HT-up at every x in [t, top] with h x <= h t + 1 over the high band (GapTwo's hypothesis, used at g = 2)
holds. A model with a cycle above t and WB(t) true refutes WideBase at gap g; with GT(t) true at g = 2 it refutes
GapTwo. Also prints, for the chordless cycles above t with meet exactly t, whether some edge meet equals t (free edge)."""
import sys, glob
from bf370 import load
def run(files):
    for fn in files:
        try: Ms = load(fn)
        except Exception as ex: print('skip', fn, ex); continue
        for mi, M in enumerate(Ms):
            k = M.k; n = M.n; h = M.h; le = M.le; F = M.F
            X = M.nodes()
            if not M.core(X): continue
            for t in range(n):
                if h[t] > k - 1: continue
                C = M.core([q for q in X if le[t][q]])
                if not C: continue
                g = k - h[t]
                wb = not any(le[t][y] and h[y] >= h[t] + 3 and le[F[t][y]][t] for y in range(n))
                hb = not any(le[t][y] and h[y] >= k + 2 and le[F[t][y]][t] for y in range(n))
                gt = all(M.ht_up(x) for x in range(n) if le[t][x] and h[x] <= h[t] + 1)
                free = None
                if g == 2:
                    free = []
                    for cyc in M.simple_cycles(C, 9):
                        if M.meet_of(cyc) != t: continue
                        m = len(cyc); em = [M.meet[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
                        free.append(t in em)
                if wb or (g == 2 and gt):
                    print('!!', fn.split('/')[-1], mi, 'k', k, 't', t, 'h', h[t], 'gap', g, 'WB', wb, 'HB', hb, 'GT', gt, 'free', free)
                else:
                    print('  ', fn.split('/')[-1], mi, 'k', k, 't', t, 'gap', g, 'WB', wb, 'HB', hb, 'GT', gt, 'free-edge chordless(meet t)', free)
if __name__ == '__main__':
    run(sys.argv[1:])
