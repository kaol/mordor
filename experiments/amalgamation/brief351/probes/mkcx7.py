# builds cx7.py from a copy of direct350/pc6.py; every anchor must match exactly once
src = open('/home/user/mordor/experiments/amalgamation/direct350/pc6.py').read()
def rep(old, new):
    global src
    assert src.count(old) == 1, ('anchor', old[:60], src.count(old))
    src = src.replace(old, new)
rep('"""§34.3z³⁵⁰ (direct round)', '''"""brief run 40 (amr_run75), RUN 5 = LEAD RUN: pc6.py + columns CX, CXm, PG.
  CX   SAT = a W(k) ∧ DiagFree(k) model with an on-time q ∈ R_k whose first landing λ_k q (h ≤ k+1, predecessor
       of height > k+1, on row q's descent from ⊤) has F(q, λ) = q AND λ ∈ R_k.          SAT refutes CellExit
  CXm  mutant (hypothesis F(q, λ) = q weakened to Φ_q(λ) ≤ q): some on-time q ∈ R_k with Φ_q(λ_k q) ≤ q and
       λ_k q ∈ R_k.                                                                     SAT refutes the mutant
  PG   SAT = an on-time q ∈ R_k with q ≤ λ_k q, λ_k q ∉ R_k and Φ_q(λ_k q) < q        expected UNSAT (PhiGap, paper)
§34.3z³⁵⁰ (direct round)''')
rep("""        elif c in ('CF', 'CFm'):""", """        elif c in ('CX', 'CXm', 'PG'):
            xs = []
            for q in onq:
                for z in lowz:
                    if c == 'PG' and not le[q][z]: continue
                    x = E.v('X', c, q, z); xs.append(x)
                    add([-x, r(k, q)]); add([-x, LAND(q, z)])
                    if c == 'CX': add([-x, f(q, z, q)]); add([-x, r(k, z)])
                    if c == 'CXm': add([-x] + [PHI(q, z, v) for v in range(n) if le[v][q]]); add([-x, r(k, z)])
                    if c == 'PG': add([-x] + [PHI(q, z, v) for v in range(n) if le[v][q] and v != q]); add([-x, -r(k, z)])
            add([-s] + xs)
        elif c in ('CF', 'CFm'):""")
rep("""        if c == 'CFm': assert""", """        if c == 'CX': assert any(lam(q) is not None and F[q][lam(q)] == q and lam(q) in R[k] for q in Q), 'CX replay'
        if c == 'CXm': assert any(lam(q) is not None and le[phi(q, lam(q))][q] and lam(q) in R[k] for q in Q), 'CXm replay'
        if c == 'PG': assert any(lam(q) is not None and le[q][lam(q)] and lam(q) not in R[k] and le[phi(q, lam(q))][q] and phi(q, lam(q)) != q for q in Q), 'PG replay'
        if c == 'CFm': assert""")
rep("""    json.dump(models, open('pc4_'""", """    json.dump(models, open('cx7_'""")
open('cx7.py', 'w').write(src)
print('ok')
