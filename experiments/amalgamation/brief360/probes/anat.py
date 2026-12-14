"""brief run 43, anat.py — exact anatomy of the MCc-refuting models (no SAT; brute force on stored models).
For each stored model (bank s359_mcc_k2_h6, direct359/abs2_models.json, abs3 LH models if any) and each chordless
first-landing exit-up cycle c_0 -> ... -> c_{m-1} (m >= 4) of height-k rows with meet s0:
  lines L_i = lam(c_i) = c_i v c_{i+1}; edge meets e_i = c_i ^ c_{i+1}
  HT violators: t <= some row (any height), with some B, h B >= k+2, F(t,B) <= t; printed with the rows/lines above t,
  whether t = some e_i, the witnesses B and whether each B lies above a line (L_i <= B) and which.
  hinge points: for each edge i (shared point b = c_{i+1} of L_i, L_{i+1}) and each s <= e_i with HT at s above L_i,
  U = least F s-prefixed above L_i v L_{i+1}, w = a minimal-height high w in [L_i, U] with F s w v L_i <= w, psi = F s w v s.
usage: python3 anat.py OUT.json"""
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss
from rstages import stages, a_of
A = '/home/user/mordor/experiments/amalgamation/'

def desc(F, x, top):
    v = top; out = []
    while v not in out: out.append(v); v = F[x][v]
    return out

def analyse(sets, F, k, label, cyc_given=None):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; jn = L.join; mt = L.meet; top = L.top
    lam = {}
    for x in range(n):
        if h[x] != k: continue
        d = desc(F, x, top); i = next((i for i, v in enumerate(d) if h[v] <= k + 1), None)
        if i is not None: lam[x] = d[i]
    X = [x for x in lam if le[x][lam[x]] and lam[x] != x]
    succ = {c: [e for e in X if e != c and le[e][lam[c]] and lam[e] != lam[c]] for c in X}
    st = stages(L, F); inR = lambda z, i: st[z] is not None and st[z] <= i
    world = (not inR(top, k + 1) and all(h[z] <= k + 1 for z in range(n) if inR(z, k + 1))
             and any(h[z] > k for z in range(n) if inR(z, k)))
    # chordless simple cycles in the exit-up digraph, length >= 4
    cycs = []
    def dfs(path):
        c = path[-1]
        for e in succ[c]:
            if e == path[0] and len(path) >= 4:
                m = len(path)
                ok = all(not (path[j] in succ[path[i]]) for i in range(m) for j in range(m) if j != (i + 1) % m)
                if ok and path[1] < path[-1]: cycs.append(list(path))
            elif e > path[0] and e not in path and len(path) < 8: dfs(path + [e])
    for c in X: dfs([c])
    if cyc_given is not None: cycs = [c for c in cycs if sorted(c) == sorted(cyc_given)] or cycs
    res = []
    for cyc in cycs:
        m = len(cyc); lines = [lam[c] for c in cyc]
        s0 = cyc[0]
        for c in cyc: s0 = mt[s0][c]
        e = [mt[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
        below = [t for t in range(n) if any(le[t][c] for c in cyc)]
        def HTwit(t): return [B for B in range(n) if h[B] >= k + 2 and le[F[t][B]][t]]
        viol = []
        for t in below:
            W = HTwit(t)
            if not W: continue
            viol.append(dict(t=t, h=h[t], rows=[i for i, c in enumerate(cyc) if le[t][c]],
                             lines=[i for i, l in enumerate(lines) if le[t][l]],
                             edge=[i for i in range(m) if e[i] == t], below_edge=[i for i in range(m) if le[t][e[i]]],
                             B=W, B_above_lines=sorted({i for B in W for i, l in enumerate(lines) if le[l][B]}),
                             minB=[B for B in W if not any(B2 != B and le[B2][B] for B2 in W)],
                             inRk=inR(t, k), inRk1=inR(t, k - 1) if k >= 1 else None))
        hinge = []
        for i in range(m):
            L0, L1 = lines[i], lines[(i + 1) % m]; b = cyc[(i + 1) % m]
            for s in range(n):
                if not le[s][e[i]]: continue
                if any(le[F[s][B]][s] for B in range(n) if h[B] >= k + 2 and le[L0][B]): hinge.append(dict(edge=i, s=s, HT=False)); continue
                Us = [T for T in range(n) if le[L0][T] and le[L1][T] and le[F[s][T]][T]]
                U = Us[0]
                for T in Us: U = mt[U][T]
                ws = [w for w in range(n) if le[L0][w] and le[w][U] and h[w] >= k + 2 and le[jn[F[s][w]][L0]][w]]
                hmin = min(h[w] for w in ws); ws = [w for w in ws if h[w] == hmin]
                psis = sorted({jn[F[s][w]][s] for w in ws})
                hinge.append(dict(edge=i, s=s, HT=True, U=U, w=ws, psi=psis, psi_h=[h[p] for p in psis],
                                  psi_viol=[p for p in psis if HTwit(p)]))
        res.append(dict(label=label, n=n, H=L.height, world=world, cycle=cyc, lines=lines, lines_h=[h[l] for l in lines],
                        meet=s0, meet_h=h[s0], edges=e, edges_h=[h[x] for x in e],
                        atoms_below_rows={c: [t for t in L.covers_dn[c]] for c in cyc},
                        viol=viol, hinge=hinge))
    return res

if __name__ == '__main__':
    out = []
    b = json.load(open(A + 'bank/s359_mcc_k2_h6.json'))
    out += analyse(b['sets'], b['F'], b['k'], 'bank s359_mcc_k2_h6')
    for j, md in enumerate(json.load(open(A + 'direct359/abs2_models.json'))):
        out += analyse(md['sets'], md['F'], md['k'], f"abs2 #{j} {md['col']} {' '.join(md['args'])} idx {md['idx']}", md['cycle'])
    json.dump(out, open(sys.argv[1], 'w'), default=str)
    C = collections.Counter()
    for r in out:
        print('==', r['label'], 'n', r['n'], 'H', r['H'], 'world', r['world'], 'cycle', r['cycle'], 'lines', r['lines'],
              'meet', r['meet'], 'edges', r['edges'], 'edges_h', r['edges_h'])
        for v in r['viol']:
            print('   viol t', v['t'], 'h', v['h'], 'rows', v['rows'], 'lines', v['lines'], 'edge', v['edge'], 'below_edge',
                  v['below_edge'], 'minB', v['minB'], 'B_above_lines', v['B_above_lines'])
        for hg in r['hinge']:
            if hg['HT']: print('   hinge edge', hg['edge'], 's', hg['s'], 'U', hg['U'], 'w', hg['w'], 'psi', hg['psi'], 'psi_h', hg['psi_h'], 'psi_viol', hg['psi_viol'])
            else: print('   hinge edge', hg['edge'], 's', hg['s'], 'HT fails at s')
        vt = [v for v in r['viol'] if v['h'] < 2]
        C['models'] += 1
        C['viol_atoms_in_some_edge_meet'] += any(v['edge'] for v in vt)
        C['viol_atom_below_exactly_one_row'] += any(len(v['rows']) == 1 for v in vt)
        C['viol_any_row'] += any(v['h'] == 2 for v in r['viol'])
        psiset = {p for hg in r['hinge'] if hg['HT'] for p in hg['psi']}
        C['viol_atom_is_psi'] += any(v['t'] in psiset for v in vt)
    print(dict(C))
