"""Write minimized/selected counterexamples into ../cex/ as JSON {sets, F, statement, coords, source}.
Coordinates from the definitions: |L|, H, width (largest antichain, exact), k (most colours below one pair-join), N,
fixed atoms (bank.M). Each model is re-checked with ks_probe.check for the column it refutes before it is written."""
import sys, os, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import ks_probe as K
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation')
import bank

def width(L):
    n = L.n; best = 1
    comp = [[L.le[i][j] or L.le[j][i] for j in range(n)] for i in range(n)]
    def grow(cur, cand):
        nonlocal best
        best = max(best, len(cur))
        for idx, x in enumerate(cand):
            if len(cur) + len(cand) - idx <= best: return
            grow(cur + [x], [y for y in cand[idx + 1:] if not comp[x][y]])
    grow([], list(range(n)))
    return best

def coords(sets, F):
    L = K.ss.Lat(sets); M = bank.M(sets, F)
    col, info = K.check(L, F)
    return dict(n=L.n, H=L.rank[L.top], width=width(L), k=info.get('Cm'), N=M.N, branch=M.branch,
                fixed=[q for q in M.atoms if M.fixed(q)], w0=M.w0), col

def write(src, idx, column, name, statement):
    d = json.load(open(src)); d = d if isinstance(d, list) else [d]; m = d[idx]
    F = json.loads(m['F']) if isinstance(m['F'], str) else m['F']
    co, col = coords(m['sets'], F)
    assert col[column], ('model does not refute', column)
    out = dict(sets=m['sets'], F=F, statement=statement, refutes_column=column, coords=co, source=f'{src}#{idx}')
    json.dump(out, open(os.path.join(HERE, '..', 'cex', name), 'w'))
    print(name, co)

if __name__ == '__main__':
    R = os.path.join(HERE, '..', 'runs'); A = '/home/user/mordor/experiments/amalgamation'
    hw = json.load(open(os.path.join(R, 'ks_HW_planted_6_5_3_30_3.json')))
    i = min(range(len(hw)), key=lambda j: len(hw[j]['sets']))
    write(os.path.join(R, 'ks_HW_planted_6_5_3_30_3.json'), i, 'HW', 'b28_w0cg_hint_h6.json',
          'Programme C (W0+CG => hint): in W0 (a(bot)=bot, ZT, n1, h(top)>=3, every row of Z lands, Tb at every row of Z) '
          'with ColourGain at every row of Z and W extras (colours unbounded, some pair-join), NoFix dropped, hint holds. '
          'Fails: a bad pair exists (the model has one mu-fixed atom).')
    write(os.path.join(A, 'direct317', 'uc_JA_planted_6_5_3_30_3_noPLS.json'), 8, 'KJS', 'b28_kjs_h6.json',
          'KJS: in W+ with NoFix and a bad pair, D_p fails at the join (h 2, in Z) of a bad pair one of whose colours lands '
          'at the other colour or at the join, or at a star landing. Fails (stored model, bank replay): the only D_p '
          'violator 14 = 4 v 5 is the join of the K-edge bad pair (4,5) with lambda(4) = 11 (h 2, in Z, != join).')
