"""Writes cex/*.json {sets, F, statement, coords, source, check} for the refutations of brief run 27; every model is
re-checked here by pin_check.profile (definitional) before it is written."""
import sys, json, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, '/home/user/mordor/experiments/amalgamation')
from pin_check import profile, frontier, kdef, ss
import uc_probe as U
B = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); A = '/home/user/mordor/experiments/amalgamation/'
def load(fn, i):
    Ms = json.load(open(fn)); Ms = Ms if isinstance(Ms, list) else [Ms]; m = Ms[i]
    return m['sets'], (json.loads(m['F']) if isinstance(m['F'], str) else m['F'])
def coords(sets, F):
    L = ss.Lat(sets); p = profile(sets, F, L); _, info = U.check(L, F)
    D = sorted({x for x in p['PJ'] if x in p['TbDef'] or x in p['CGDef']})
    return L, p, D, dict(n=p['n'], H=p['H'], width=p['width'], N=info.get('N'), k_maxColoursUnderPJ=info.get('Cm'),
                         defect_rows=D, TbDef=p['TbDef'], hint=p['hint'], closedHint=p['closedHint'], sinks=p['sinks'],
                         lam=p['lam'], bad=p['bad'], selfc=p['selfc'])
W1 = "one-defect world W0^(1): W0 (a(bot)=bot, ZT, n1, h(top)>=3, every row of Z lands, Tb at every row of Z) + NoFix, except Tb (and ColourGain) may fail at ONE pair-join row m*; plus W's extras (colours unbounded, some pair-join, ColourGain at colour rows)"
jobs = [
 ('b27_pin2_join_h6', B + '/runs/pin_P2_planted_6_5_3_30_3_p1.json', 1,
  'Pin2: in ' + W1 + ', a 2-cycle of colour rows at atoms (lambda(c)=d, lambda(d)=c) forces m* = c v d. Fails (smallest of 4 exact H6 models): the join of the 2-cycle (2,3) is 11, of height 3 (no pair-join at all); the single defect is 8. In the other H6 models the join has height 2 but lies outside Z.',
  lambda L, p, D: any(L.join[a][b] not in D for a, b in itertools.combinations(p['cols'], 2) if p['lam'][a] == b and p['lam'][b] == a)),
 ('b27_pin2f_width_h8', B + '/runs/pin_P2F_planted_8_7_11_8_3_p1_r5.json', 0,
  'Pin2F: in ' + W1 + ', a 2-cycle (c,d) of atom landings forces m* onto the frontier of (c,d). Fails: the 2-cycle sink {4,7} has a clean frontier; the defect is 8 = lambda(2), the Helly colour of the bad-pair-free sink {2,3} (the SU case; ClosedHint holds).',
  lambda L, p, D: any(not (set(D) & frontier(L, F_[0], a, b, p['lam'])) for a, b in itertools.combinations(p['cols'], 2) if p['lam'][a] == b and p['lam'][b] == a)),
 ('b27_pinsink_width_h8', B + '/runs/pin_PS1_planted_8_7_11_8_3_p1_r5.json', 0,
  'PinSink (and PinSink restricted to ClosedHint failing): in ' + W1 + ', for every sink S of K containing a bad pair, m* lies on the frontier of a bad pair inside S. Fails with ClosedHint FAILING: unique sink {4,7} (a clean 2-cycle); the defect is 8 = lambda(2), 2 a bad self-colour on the tail 2 -> 3 -> {4,7} of K (PLS configuration).',
  lambda L, p, D: p['closedHint'] is False and any(not any(set(D) & frontier(L, F_[0], a, b, p['lam']) for a, b in p['bad'] if a in S and b in S) for S in p['sinks'])),
 ('b27_pinhint_bank_h8', A + 'bank/s309_hint_wplus_h8.json', 0,
  'PinHint / PinClosedHint: ClosedHint (a fortiori hint) survives one defect, i.e. holds in ' + W1 + '. Fails (bank replay): exactly one Tb-defective row (8), every sink contains a bad pair.',
  lambda L, p, D: kdef(p) == 1 and p['closedHint'] is False),
 ('b27_perpair_pinned_bank_h6', A + 'bank/s309_breakland_h6.json', 0,
  'UP1 (per-pair closure in the one-defect world): m* lies on the frontier of EVERY bad pair. Fails (bank replay): one defect (5), off the frontier of some bad pair.',
  lambda L, p, D: kdef(p) == 1 and any(not (set(D) & frontier(L, F_[0], a, b, p['lam'])) for a, b in p['bad'])),
 ('b27_joinpin_bank_h6', A + 'direct314/uhb_UHL_planted_6_5_3_30_3.json', 15,
  'JoinPin: in ' + W1 + ' with ClosedHint failing, m* is the join of a bad pair. Fails (stored model): m* = 7 = lambda(1), 1 a NON-bad self-colour inside the unique sink.',
  lambda L, p, D: kdef(p) == 1 and p['closedHint'] is False and not any(L.join[a][b] in D for a, b in p['bad'])),
 ('b27_badselfatdefect_bank_h6', A + 'direct315/uc_V0_planted_6_5_3_30_3_selfBad.json', 9,
  'BadSelfAtDefect (bad self-colours exist only at the defect): in ' + W1 + ', every bad self-colour c with lambda(c) in Z has lambda(c) = m*. Fails (stored model): bad self-colour 4 lands at 6 (Tb holds there); the defect is 5.',
  lambda L, p, D: kdef(p) == 1 and any(c in p['selfbad'] and F_[0][0][p['lam'][c]] == 0 and p['lam'][c] not in D for c in p['selfc'])),
]
os.makedirs(B + '/cex', exist_ok=True)
for name, fn, i, st, chk in jobs:
    sets, F = load(fn, i); F_ = [F]
    L, p, D, co = coords(sets, F)
    ok = chk(L, p, D) and p['base'] and p['nofix'] and len(D) <= 1
    assert ok, (name, co)
    json.dump(dict(sets=sets, F=F, statement=st, coords=co, source=os.path.relpath(fn, '/') if not fn.startswith(B) else os.path.relpath(fn, B),
                   check='pin_check.profile: base, NoFix, <= 1 defective pair-join row, and the refuted conclusion fails'),
              open(f'{B}/cex/{name}.json', 'w'), default=str)
    print(name, {k: co[k] for k in ('n', 'H', 'width', 'N', 'k_maxColoursUnderPJ', 'defect_rows', 'closedHint')})
