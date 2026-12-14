"""Brief run 44 anatomy part 2: for each stored cycle model, the rows of R_{k-2} whose a-image is high (h >= k+2), with
their relation to the cycle (below which rows / lines; meets with rows), F(r, T) and the descent of r.
  python3 anat44b.py FILE.json ..."""
import sys, json
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run86/brief/probes')
from anat44 import analyse
for fn in sys.argv[1:]:
    M = json.load(open(fn)); Ms = M if isinstance(M, list) else [M]
    for m in Ms:
        import io, contextlib
        with contextlib.redirect_stdout(io.StringIO()): L, F, R, A, B, Sx = analyse(m, fn)
        k = m['k']; h = L.rank; le = L.le; top = L.top; n = L.n
        def desc(g):
            out = [top]
            for _ in range(L.height + 2): out.append(F[g][out[-1]])
            return out
        def lam(q): return next((z for z in desc(q) if h[z] <= k + 1), top)
        print('==', fn.split('/')[-1], 'k', k, 'cycle', sorted(Sx))
        for j in range(k):
            print('  R_%d:' % j, sorted((x, h[x]) for x in R[j]) if len(R[j]) < 20 else len(R[j]))
            hi = [r for r in R[j] if h[A[r]] >= k + 2]
            for r in hi:
                print('   R_%d row %d h %d a=%d h %d; F(r,top)=%d; desc %s; below rows %s; below lines %s; rows below r %s' % (
                    j, r, h[r], A[r], h[A[r]], F[r][top], desc(r)[:6], [q for q in Sx if le[r][q]], [q for q in Sx if le[r][lam(q)]],
                    [q for q in Sx if le[q][r]]))
            bt = [y for y in range(n) if B[y] in R[j] and h[y] >= k + 2]
            if bt: print('   high y with b(y) in R_%d:' % j, [(y, B[y]) for y in bt])
        print('  rows: a, F(q,lam), lam, rise?', [(q, A[q], F[q][lam(q)], lam(q), le[q][A[q]]) for q in sorted(Sx)])
