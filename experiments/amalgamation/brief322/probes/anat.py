"""samples only: anatomy of colour landings, self-colours, stars, fixed atoms."""
import sys, mdl
def nm(M, y):
    if y is None: return 'None'
    if M.h[y] == 1: return f'a{y}'
    ats = [a for a in M.atoms if M.le[a][y]]
    return f'{"Z" if y in M.Z else "X"}{y}h{M.h[y]}[' + ','.join(map(str, ats)) + ']'
def show(M):
    print(f'n={M.n} H={M.h[M.top]} cols={M.cols} fixed={[q for q in M.atoms if M.fixed(q)]} bad={M.bad()}')
    for c in M.cols:
        p = M.lam(c); ex = M.exit_(c)
        print(f'  c{c}: lam={nm(M,p)} self={M.self_(c)} exit={ex} xc={M.phi[p] if ex else "-"} K={sorted(M.K(c))} hcs={c in M.hcs}')
    for c in M.cols:
        if M.self_(c) and M.lam(c) in M.Z:
            m = M.lam(c); print(f'  self c{c} m={nm(M,m)} S={M.S(m)} star={M.star(m)} wits={M.wits(m)}')
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        for M in mdl.load(fn): show(M)
