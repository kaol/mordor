"""brief run 43, poly.py — the edge-meet polygon of a chordless cycle, on STORED models (brute force, no SAT).
For a chordless cycle c_0..c_{m-1} (height k) with meet s and edge meets e_i = c_i ^ c_{i+1}:
  compress consecutive equal edge meets to the cyclic sequence a_1..a_r; junction rows J_j = the row between the arc of
  a_j and the arc of a_{j+1} (J_j = a_j v a_{j+1} when both have height k-1).
  T' = least F s-prefixed element above every junction row.
  AtomHinge(a_j): a_j <= F(s, T') v s.  (If it holds for every a_j, noClosedCycleK's closing step at level k-1 gives a
  contradiction; so in every stored cycle model some a_j FAILS it.)
  HT(t): no B of height >= k+2 with F(t, B) <= t.   HT3(s): no B of height >= k+1 above a junction row with F(s,B) <= s.
Prints, per model: the polygon, which atoms fail AtomHinge, which atoms fail HT, and the hinge witnesses w (minimal
high w in [J, U] with F s w v J <= w, U = least F s-prefixed above J_{j-1} v J_j) with their heights.
usage: python3 poly.py MODELS.json [MODELS.json ...]   (files with keys sets, F, k, cycle)"""
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss

def lfp_above(L, F, s, lo):
    n = L.n; le = L.le; mt = L.meet
    Us = [T for T in range(n) if all(le[x][T] for x in lo) and le[F[s][T]][T]]
    U = Us[0]
    for T in Us: U = mt[U][T]
    return U

def analyse(sets, F, k, cyc):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; jn = L.join; mt = L.meet
    m = len(cyc); s = cyc[0]
    for c in cyc: s = mt[s][c]
    e = [mt[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
    # arcs: rotate so that e[-1] != e[0]
    if len(set(e)) == 1: return dict(case='common cover')
    r0 = next(i for i in range(m) if e[i] != e[i - 1])
    seq = [(e[(r0 + t) % m], (r0 + t) % m) for t in range(m)]
    atoms = []; J = []
    for t, (x, i) in enumerate(seq):
        if t == 0 or x != seq[t - 1][0]: atoms.append(x); J.append(None)
        J[-1] = cyc[(i + 1) % m]                      # last row of this arc = junction with the next arc
    r = len(atoms)
    HT = lambda t: not any(le[F[t][B]][t] for B in range(n) if h[B] >= k + 2)
    HT3 = not any(le[F[s][B]][s] for B in range(n) if h[B] == k + 1 and any(le[j][B] for j in J))
    Tp = lfp_above(L, F, s, J)
    out = dict(case='polygon', m=m, r=r, s=s, s_h=h[s], atoms=atoms, atoms_h=[h[a] for a in atoms], J=J, Tp=Tp,
               HT_s=HT(s), HT3_s=HT3, HT_atoms=[HT(a) for a in atoms],
               hinge=[le[a][jn[F[s][Tp]][s]] for a in atoms], wit=[])
    for j in range(r):
        a = atoms[j]; Jp, Jn = J[j - 1], J[j]          # a_j lies on J_{j-1} (start of its arc) and J_j (end)
        for L0, L1 in ((Jn, Jp), (Jp, Jn)):
            U = lfp_above(L, F, s, [L0, L1])
            ws = [w for w in range(n) if le[L0][w] and le[w][U] and h[w] >= k + 1 and le[jn[F[s][w]][L0]][w]]
            hm = min(h[w] for w in ws); ws = [w for w in ws if h[w] == hm]
            out['wit'].append(dict(atom=a, L0=L0, L1=L1, U=U, U_h=h[U], w=ws, w_h=hm,
                                   Fsw=[F[s][w] for w in ws], Fsw_le_s=[le[F[s][w]][s] for w in ws],
                                   w_is_line=[any(w == jn[cyc[i]][cyc[(i + 1) % m]] for i in range(m)) for w in ws]))
    return out

if __name__ == '__main__':
    C = collections.Counter()
    for fn in sys.argv[1:]:
        Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]
        for j, md in enumerate(Ms):
            if 'cycle' not in md: continue
            o = analyse(md['sets'], md['F'], md['k'], md['cycle'])
            tag = f"{fn.split('/')[-1]}#{j} {md.get('col', '')}"
            if o['case'] != 'polygon': print(tag, o); continue
            fail = [a for a, ok in zip(o['atoms'], o['hinge']) if not ok]
            badHT = [a for a, ok in zip(o['atoms'], o['HT_atoms']) if not ok]
            print(tag, 'm', o['m'], 'r', o['r'], 's', o['s'], 'h(s)', o['s_h'], 'atoms', o['atoms'], 'J', o['J'], "T'", o['Tp'],
                  'HT_s', o['HT_s'], 'HT3_s', o['HT3_s'], 'AtomHinge fails at', fail, 'HT fails at atoms', badHT)
            for wd in o['wit']:
                if not all(wd['Fsw_le_s']) and wd['w_h'] >= md['k'] + 2: continue
                print('     atom', wd['atom'], 'L0', wd['L0'], 'L1', wd['L1'], 'U', wd['U'], 'h(U)', wd['U_h'], 'w', wd['w'],
                      'h(w)', wd['w_h'], 'F(s,w)', wd['Fsw'], '<=s', wd['Fsw_le_s'], 'w a cycle line', wd['w_is_line'])
            C['models'] += 1; C['HT3_s fails'] += not o['HT3_s']; C['some AtomHinge fails'] += bool(fail)
            C['failing atom violates HT'] += bool(set(fail) & set(badHT)); C['some atom violates HT'] += bool(badHT)
            C['every failing atom violates HT'] += bool(fail) and set(fail) <= set(badHT)
    print(dict(C))
