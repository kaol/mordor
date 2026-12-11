# adds the vacuity column CC to cx7.py (anchors asserted once)
src = open('cx7.py').read()
def rep(old, new):
    global src
    assert src.count(old) == 1, ('anchor', old[:60], src.count(old))
    src = src.replace(old, new)
rep("""  PG   SAT = an on-time""", """  CC   vacuity of CellExit's hypothesis: SAT = some on-time q ∈ R_k with F(q, λ_k q) = q (no condition on λ)
  PG   SAT = an on-time""")
rep("""        elif c in ('CX', 'CXm', 'PG'):""", """        elif c == 'CC':
            xs = []
            for q in onq:
                for z in lowz:
                    x = E.v('X', c, q, z); xs.append(x)
                    add([-x, r(k, q)]); add([-x, LAND(q, z)]); add([-x, f(q, z, q)])
            add([-s] + xs)
        elif c in ('CX', 'CXm', 'PG'):""")
rep("""        if c == 'CX': assert""", """        if c == 'CC': assert any(lam(q) is not None and F[q][lam(q)] == q for q in Q), 'CC replay'; line.append('lam_in_Rk=' + str([lam(q) in R[k] for q in Q if lam(q) is not None and F[q][lam(q)] == q]))
        if c == 'CX': assert""")
open('cx7.py', 'w').write(src)
print('ok')
