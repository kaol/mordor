"""brief370: build ex370.py from direct369/ex49.py by asserted exact patches (each anchor must occur exactly once).
New columns (use with flag `noworld`: no world clauses at all; every HT clause below is guarded by the column selector):
  base t: one-hot over the elements of height k-2 (gap 2: t = ⊥ at k = 2, an atom at k = 3); every row of S lies above t.
  S: nonempty successor-closed set of height-k rows q < λ_q (exit-up edges c → e: e ≤ λ_c, λ_e ≠ λ_c), as in NCCr.
  HT-up at x over band b: no column y >= x with h y >= b and F(x, y) <= x.   High band b = k + 2.
  TG  SAT = such S above some t with HT-up (high band) at t AND at every TRIPLE x of S
          (x = c ⊓ e = e ⊓ f for edges c → e → f inside S, f ≠ c, x >= t).          SAT refutes TripleGap(k)
  EG  SAT = same with HT-up at t and at EVERY edge meet c ⊓ e (c → e inside S, >= t). SAT refutes EdgeGap(k)
          (= EdgeMCc in HU form at depth 2 above t)
  M1  SAT = same with HT-up at t only (calibrated mutant: RU1 of §34.3z³⁶⁹, banked s369_ru1_mutant_k3_h6)
  M1x SAT = M1 and the meet of S is exactly t (no upper cover of t below every row of S): mutant aimed at depth 2
  M2  SAT = same with HT-up at the edge meets of S only, none at t (mutant: relative of s360_edgeonly_k2_h6)
  M3  SAT = same with HT-up at t and at every edge meet of S that is NOT a triple of S (calibrated mutant: TG with its
          triple clause moved to the complementary edge meets; s359 fails HT only at its triple 5)
  WB3 SAT = a cycle S of height-k rows (no base) with HU_{k-1} (high band at every x of height <= k-1) AND HT-up
          at ⊥ over the band h y >= 3 (gap-3 base band h ⊥ + 3; at k = 3 the band starts at k).   SAT refutes WideBot(3)
  WB4 SAT = same with the ⊥ band h y >= 4 only (mutant: one extra column height instead of two)
Every SAT model is replayed by brute force inside the tester (S successor-closed, base, every HT clause) and stored.
"""
import sys
src = open('/home/user/mordor/experiments/amalgamation/direct369/ex49.py').read()
def rep(old, new):
    global src
    assert src.count(old) == 1, ('anchor count', src.count(old), old[:60])
    src = src.replace(old, new)

rep('"""§34.3z³⁶⁹: ex49.py', '"""' + __doc__.replace('"""', '') + '"""\n"""§34.3z³⁶⁹: ex49.py')
rep("for c_ in COLS: print('  column', c_, '|', SEM.get(c_, 'see docstring'), flush=True)",
    "SEM.update({'TG': 'SAT = succ-closed S above a gap-2 base t with HT-up at t and at every triple of S: TripleGap fails', "
    "'EG': 'SAT = same with HT-up at t and every edge meet of S: EdgeGap fails', 'M1': 'SAT = same with HT-up at t only (mutant)', "
    "'M2': 'SAT = same with HT-up at the edge meets only (mutant)', 'M1x': 'SAT = M1 with meet(S) = t exactly (mutant at depth 2)', 'WB3': 'SAT = a cycle with HU_{k-1} and HT-up at bot over h y >= 3: WideBot(3) fails', "
    "'WB4': 'SAT = a cycle with HU_{k-1} and HT-up at bot over h y >= 4 (mutant)', 'M3': 'SAT = same with HT-up at t and at every NON-triple edge meet of S (calibrated mutant of TG)'})\n"
    "NEWCOLS = ('TG', 'EG', 'M1', 'M1x', 'M2', 'WB3', 'WB4', 'M3')\n"
    "for c_ in COLS: print('  column', c_, '|', SEM.get(c_, 'see docstring'), flush=True)")
rep("""        if col == 'vac': continue
""", """        if col == 'vac': continue
        if col in NEWCOLS:
            Sm = lambda q, col=col: v('S', col, q)
            def nopre_up(x, guard, b0=k + 2):
                for y in range(n):
                    if h[y] >= b0 and le[x][y]: add(guard + [-pre(x, y)])
            if col in ('WB3', 'WB4'):
                for x in range(n):
                    if h[x] <= k - 1: nopre_up(x, [-s])
                nopre_up(0, [-s], 3 if col == 'WB3' else 4)
            else:
                cands = [t for t in range(n) if h[t] == k - 2]
                add([-s] + [v('At', col, t) for t in cands])
                for t in cands:
                    At = v('At', col, t)
                    for q in on:
                        if not le[t][q]: add([-s, -At, -Sm(q)])
                    if col in ('TG', 'EG', 'M1', 'M1x', 'M3'): nopre_up(t, [-s, -At])
                    if col == 'M1x':
                        for u in L.covers_up[t]: add([-s, -At] + [Sm(q) for q in on if not le[u][q]])
                    if col in ('EG', 'M2'):
                        for c in on:
                            for e in on:
                                if c == e or not le[t][L.meet[c][e]]: continue
                                nopre_up(L.meet[c][e], [-s, -At, -Sm(c), -Sm(e), -ED(c, e, 'r')])
                    if col == 'M3':
                        trv = {}
                        for c in on:
                            for e in on:
                                if c == e: continue
                                x = L.meet[c][e]
                                if not le[t][x]: continue
                                for f in on:
                                    if f in (c, e) or L.meet[e][f] != x: continue
                                    w = v('M3w', t, c, e, f); iff_and(w, [Sm(c), Sm(e), Sm(f), ED(c, e, 'r'), ED(e, f, 'r')])
                                    trv.setdefault(x, []).append(w)
                        for x, ws in trv.items():
                            add([-v('M3tr', t, x)] + ws)
                            for w in ws: add([-w, v('M3tr', t, x)])
                        for c in on:
                            for e in on:
                                if c == e or not le[t][L.meet[c][e]]: continue
                                x = L.meet[c][e]
                                g = [-s, -At, -Sm(c), -Sm(e), -ED(c, e, 'r')] + ([v('M3tr', t, x)] if x in trv else [])
                                nopre_up(x, g)
                    if col == 'TG':
                        for c in on:
                            for e in on:
                                if c == e: continue
                                x = L.meet[c][e]
                                if not le[t][x]: continue
                                for f in on:
                                    if f in (c, e) or L.meet[e][f] != x: continue
                                    nopre_up(x, [-s, -At, -Sm(c), -Sm(e), -Sm(f), -ED(c, e, 'r'), -ED(e, f, 'r')])
            add([-s] + [Sm(q) for q in on])
            for c in on:
                add([-Sm(c), v('Xr', c)])
                ts = []
                for e in on:
                    if e == c: continue
                    tt = v('Sout', col, c, e); iff_and(tt, [Sm(e), ED(c, e, 'r')]); ts.append(tt)
                add([-Sm(c)] + ts)
            continue
""")
rep("""        if col in ('NCCd', 'CBy', 'CBm'):
            Ssol""", """        if col in NEWCOLS:
            Ssol = [q for q in on if v('S', col, q) in val]; assert Ssol, 'S empty'
            rowsr = [q for q in on if lam(q) != top and le[q][lam(q)] and lam(q) != q]
            assert all(q in rowsr and any(edge(q, e) for e in Ssol) for q in Ssol), 'S succ-closed replay'
            htu = lambda x, b0: not any(h[y] >= b0 and le[x][y] and le[F[x][y]][x] for y in range(n))
            if col in ('WB3', 'WB4'):
                assert all(htu(x, k + 2) for x in range(n) if h[x] <= k - 1), 'HU replay'
                assert htu(0, 3 if col == 'WB3' else 4), 'base band replay'
                base = None
            else:
                Ed = [(c, e) for c in Ssol for e in Ssol if edge(c, e)]
                trip = {L.meet[c][e] for (c, e) in Ed for (e2, f) in Ed if e2 == e and f != c and L.meet[e][f] == L.meet[c][e]}
                base = []
                for t in range(n):
                    if h[t] != k - 2 or not all(le[t][q] for q in Ssol): continue
                    c1 = htu(t, k + 2) if col in ('TG', 'EG', 'M1', 'M1x', 'M3') else True
                    if col == 'M1x': c1 = c1 and not any(all(le[u][q] for q in Ssol) for u in L.covers_up[t])
                    c2 = all(htu(L.meet[c][e], k + 2) for c, e in Ed if le[t][L.meet[c][e]]) if col in ('EG', 'M2') else True
                    c3 = all(htu(x, k + 2) for x in trip if le[t][x]) if col == 'TG' else True
                    if col == 'M3': c2 = all(htu(L.meet[c][e], k + 2) for c, e in Ed if le[t][L.meet[c][e]] and L.meet[c][e] not in trip)
                    if c1 and c2 and c3: base.append(t)
                assert base, 'base/HT replay'
            mt = Ssol[0]
            for q in Ssol: mt = L.meet[mt][q]
            out.append((col, 'SAT', dict(F=F, cycle=sorted(Ssol), lam=[lam(q) for q in sorted(Ssol)], meet=mt, hmeet=h[mt], base=base)))
            continue
        if col in ('NCCd', 'CBy', 'CBm'):
            Ssol""")
rep("line.append(f\"{col}:{st}(cycle={m['cycle']} lam={m['lam']} meet={m['meet']} h={m['hmeet']})\")", "line.append(f\"{col}:{st}(cycle={m['cycle']} lam={m['lam']} meet={m['meet']} h={m['hmeet']} base={m.get('base')})\")")
rep("if models: json.dump(models, open('ex49_' + '_'.join(sorted(ABL)) + '_' + '_'.join(COLS[:3]) + '_' + '_'.join([str(k)] + rest[:5] + ([f'p{part[0]}'] if part else [])) + '.json', 'w'))",
    "if models: json.dump(models, open('../runs/ex370_' + '_'.join(COLS) + '_' + '_'.join([str(k)] + [a.replace('/', '').replace('.json', '')[-24:] for a in rest[:5]] + ([f'p{part[0]}'] if part else [])) + '.json', 'w'))")
open('/home/user/mordor/experiments/amalgamation/brief370/probes/ex370.py', 'w').write(src)
print('ex370.py written')
