# Brief run 34 (SAMPLES ONLY): iterate phi(top)-reductions (choose the reducing w of least height, i.e. the
# smallest restriction) until irreducible; report sizes, colours, fix-free sinks along the chain.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
from reduce import restrict, M
from irred2 import w0T
from jtred import base
def sinks(m):
    C = m.cols(); reach = {c: frozenset(m.clos({c})) for c in C}
    return sorted({reach[c] for c in C if all(c in reach[e] for e in reach[c])}, key=sorted)
def step(m, pick):
    cands = []
    for w in range(m.n):
        if m.h[w] < 3 or w == m.top or not m.le[m.phi[m.top]][w]: continue
        ys, s = restrict(m, w)
        if w0T(s): cands.append((s.n, w, ys, s))
    if not cands: return None
    return (min if pick == 'small' else max)(cands, key=lambda t: t[0])
def desc(m):
    fx = m.fixset(); S = sinks(m)
    return 'n%d H%d C%s fix%s ffsinks%s base%s' % (m.n, m.h[m.top], m.cols(), sorted(fx), [sorted(x) for x in S if not (x & fx)], base(m))
if __name__ == '__main__':
    pool = json.load(open(sys.argv[1])); pick = sys.argv[2]; keys = sys.argv[3].split(',') if len(sys.argv) > 3 else None
    cnt = collections.Counter()
    for i, r in enumerate(pool):
        if keys and not any(k in r['src'] for k in keys): continue
        m = M(r['sets'], r['F']); chain = [desc(m)]; had_ff = any(not (x & m.fixset()) for x in sinks(m))
        while True:
            st = step(m, pick)
            if st is None: break
            m = st[3]; chain.append(desc(m))
        end_ff = any(not (x & m.fixset()) for x in sinks(m))
        cnt['start ff-sink', had_ff, 'end ff-sink', end_ff, 'end base', bool(base(m))] += 1
        if keys: print(r['src'][-40:]); [print('   ', c) for c in chain]
    for k in sorted(cnt): print(k, cnt[k])
