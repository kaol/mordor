"""brief436 bank replay: every stored model (bank + run dirs of rounds 423-435 + brief433) with a chosen cycle sigma, >= 72
elements, sigma one simple cycle of real row edges, J_C = top.  Evaluates (lib436 brute force, written from the statements):
  world:  HU0, HU1, XE (HT at sigma's edge atoms), u in R_2
  hypotheses on d = F(bot,u) (each vacuous unless d is an atom; 'two' = d lies in >= 2 sigma-rows):
    XDR   no pin of d at B >= lam_c (c a sigma-row through d)
    XH2   two => no pin of d in [lam_c, hingeTop(d, lam_c, lam_p)] (p the sigma-predecessor of c)
    HO2   two => for each sigma-row c through d: F(d, hingeTop(d,lam_c,lam_p)) meet lam_c not <= d   [hinge OUTPUT, lead]
    HOT   two => for each sigma-row c through d: F(d, top) meet lam_c not <= d                       [output at top: mutant]
    HP2   two => for each pair c != c2 of sigma-rows through d: F(d, hingeTop(d,lam_c,lam_c2)) meet lam_c not <= d
    SEPB  for each sigma-row c through d: lam_c not <= F(d,U) v c, U = hingeTop(d,lam_c,lam_p)   [hingeK_sepb's extra hyp]
    CLP   for each sigma-row c through d: lam_p closed under F(d,.)
Prints per-model lines and a table of hypothesis failures among the u-not-in-R_2 models of the world HU0+XE."""
import json, glob, hashlib, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib436 import Lat, analyse

BASE = '/home/user/mordor/experiments/amalgamation/'
DIRS = ['bank', 'brief423', 'verdict423', 'brief425', 'verdict425', 'direct426', 'direct427', 'brief428', 'direct429',
        'direct430', 'brief431', 'verdict431', 'direct432', 'brief433', 'verdict433', 'direct434', 'direct435', 'brief436']


def hyps(r):
    L = r['L']; le, h, F = L.le, L.h, L.F
    d = r['d']; rd = r['rows_d']; pred = r['pred']
    at = h[d] == 1
    two = at and len(rd) >= 2
    pins = set(r['d_pins'])
    o = {}
    o['atom_d'] = at
    o['two'] = two
    o['d_edge_atom'] = d in r['edge_atoms']
    o['XDR'] = (not at) or not any(le[L.lam(c)][B] for c in rd for B in pins)
    def U(c):
        return L.hingeTop(d, L.lam(c), L.lam(pred[c]))
    def out(c, T):
        return not le[L.meet(F[d][T], L.lam(c))][d]
    o['XH2'] = (not two) or not any(le[L.lam(c)][B] and le[B][U(c)] for c in rd for B in pins)
    o['HO2'] = (not two) or all(out(c, U(c)) for c in rd)
    o['HOT'] = (not two) or all(out(c, L.top) for c in rd)
    ok = True
    for c in rd:
        for c2 in rd:
            if c2 != c and L.lam(c2) != L.lam(c):
                if not out(c, L.hingeTop(d, L.lam(c), L.lam(c2))): ok = False
    o['HP2'] = (not two) or ok
    o['HOW'] = (not two) or all(not le[L.meet(F[d][U(c)], L.join(L.lam(c), L.lam(pred[c])))][d] for c in rd)
    o['HOL'] = (not two) or all(out(c, U(c)) or not le[L.meet(F[d][U(c)], L.lam(pred[c]))][d] for c in rd)
    o['HTU'] = (not two) or all(not le[F[d][U(c)]][d] for c in rd)
    succ = {c: e for e, c in ((e, c) for c, e in [(pred[e], e) for e in pred])}
    succ = {pred[e]: e for e in pred}
    def US(c):
        return L.hingeTop(d, L.lam(c), L.lam(succ[c]))
    o['HOS'] = (not two) or all(out(c, US(c)) for c in rd)
    o['HOE'] = (not two) or any(out(c, U(c)) for c in rd)
    # x_c = the edge atom p meet c (= c meet e for a row through d that is not an edge atom); y_c = third atom of lam_c
    def xc(c):
        return L.meet(pred[c], c)
    o['HOx'] = (not two) or all(le[xc(c)][F[d][U(c)]] for c in rd)
    o['HOy'] = (not two) or all(not le[L.meet(L.lam(c), F[d][U(c)])][L.join(d, xc(c))] for c in rd)
    o['XHP'] = True
    if two:
        for c in rd:
            for c2 in rd:
                if c2 != c and L.lam(c2) != L.lam(c):
                    T2 = L.hingeTop(d, L.lam(c), L.lam(c2))
                    if any(le[L.lam(c)][B] and le[B][T2] for B in pins): o['XHP'] = False
    o['SEPB'] = all(not le[L.lam(c)][L.join(F[d][U(c)], c)] for c in rd) if at else True
    o['CLP'] = all(all(le[A][L.lam(pred[c])] for A in range(L.n) if le[A][L.join(F[d][A], L.lam(pred[c]))]) for c in rd)
    return o


def collect():
    seen = set(); res = []
    for dd in DIRS:
        for p in sorted(glob.glob(BASE + dd + '/**/*.json', recursive=True)):
            try:
                m = json.load(open(p))
            except Exception:
                continue
            m = m[0] if isinstance(m, list) and m else m
            if not isinstance(m, dict) or 'sets' not in m or 'F' not in m or not m.get('sigma'):
                continue
            if len(m['sets']) < 72:
                continue
            key = hashlib.md5(json.dumps([m['sets'], m['F'], sorted(m['sigma'].items())]).encode()).hexdigest()
            if key in seen:
                continue
            seen.add(key)
            try:
                r = analyse(m)
            except Exception as e:
                continue
            if not (r['sigma_one_cycle'] and r['sigma_real_edges'] and r['Jtop']):
                continue
            res.append((p[len(BASE):], r))
    return res


if __name__ == '__main__':
    res = collect()
    keys = ['XDR', 'XH2', 'XHP', 'HO2', 'HOL', 'HOW', 'HOT', 'HP2', 'HTU', 'HOS', 'HOE', 'HOx', 'HOy', 'SEPB', 'CLP']
    print(len(res), 'stored models (>= 72, one J_C = top cycle of real edges)')
    W = [(p, r) for p, r in res if r['HU0'] and r['XE']]
    print('world HU0+XE:', len(W), ' of which u not in R_2:', sum(1 for p, r in W if not r['u_in_R2']),
          ' HU1:', sum(1 for p, r in res if r['HU1']))
    tab = {k: [0, 0] for k in keys}   # [models in world with hyp true, of which u not in R2]
    for p, r in W:
        o = hyps(r)
        for k in keys:
            if o[k]:
                tab[k][0] += 1
                if not r['u_in_R2']:
                    tab[k][1] += 1
        if not r['u_in_R2']:
            print('  u notin R2:', p, 'n', r['L'].n, 'hd', r['hd'], 'rows_d', len(r['rows_d']),
                  {k: o[k] for k in ['d_edge_atom'] + keys})
    print('hypothesis | models of HU0+XE+hyp | of which u notin R2 (= candidate failures = refutations by the bank)')
    for k in keys:
        print('  %-5s %4d %4d' % (k, tab[k][0], tab[k][1]))
