"""brief393 vrf395.py: independent brute-force check of a model and a set S against the brief393 statements, written
from the statements (brief393/brief.md §3) on lat393.py (no code shared with separator_stages or the testers).
argv: model.json [S as comma list] [index in a model list]. Without S, uses the model's 'S'.
Prints, for S: rows, successor-closure, min1 (out-degree 1 and a predecessor), change edges, edge atoms, Pi and h(Pi),
J, top; per edge atom: J_t, Q_t, D_t = F(t,Q_t) v t, h(D_t), CF (D_t <= Pi), CF3 (D_t v Pi below a height-3 element);
per trace-meet edge: carried/head, region pins (U = least F_t-prefixed bound of the two lines), output at Q_t, output at
every F_t-prefixed T >= lam_c v lam_e (HOall). Then the verdict of each statement's hypothesis and conclusion."""
import sys, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief393/probes')
from lat393 import Model

raw = json.load(open(sys.argv[1]))
ms = raw if isinstance(raw, list) else [raw]
idx = int(sys.argv[3]) if len(sys.argv) > 3 else 0
md = ms[idx]
m = Model(md)
S = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 and sys.argv[2] else md['S']
S = sorted(S)
k, h, le, F, top = m.k, m.h, m.le, m.F, m.top
assert all(q in m.rows for q in S), ('not rows', [q for q in S if q not in m.rows])
st = m.structure(S)
E = st['E']
succ_closed = all(any((c, e) in E for e in S) for c in S)
min1 = all(sum(1 for e in S if (c, e) in E) == 1 and any((p, c) in E for p in S) for c in S)
eat = st['eat']; J = st['J']; Pi = m.J(eat)
print('S', S, 'lines', [m.lam(c) for c in S], 'succ-closed', succ_closed, 'min1', min1, 'change edges', st['change'],
      'edge atoms', eat, 'Pi', Pi, 'h(Pi)', h[Pi], 'J', J, 'h(J)', h[J], 'top', top, 'u', m.u)
Jt, Q, D = {}, {}, {}
for t in eat:
    Jt[t] = m.J([m.lam(c) for c in S if le[t][c]])
    Q[t] = m.least_prefixed(Jt[t], [t])
    D[t] = m.jn[F[t][Q[t]]][t]
    cf = le[D[t]][Pi]
    cf3 = any(h[y] <= k + 1 and le[m.jn[D[t]][Pi]][y] for y in range(m.n))
    print(f'  atom {t}: J_t {Jt[t]} (=J: {Jt[t] == J}) Q_t {Q[t]} D_t {D[t]} h {h[D[t]]} CF {cf} CF3 {cf3}')
car_out, head_out, car_pin, head_pin, hoall_car, hoall_head = [], [], [], [], [], []
for (c, e, t) in st['tme']:
    carried = st['carried'][(c, e, t)]
    pins = m.region_pins(c, e, t)
    oq = m.output(e, t, Q[t])
    hoall = all(m.output(e, t, T) for T in range(m.n) if le[m.jn[m.lam(c)][m.lam(e)]][T] and le[F[t][T]][T])
    print(f'  edge ({c},{e},{t}) {"carried" if carried else "HEAD"} pins {pins} out@Q_t {oq} HOall {hoall}')
    (car_out if carried else head_out).append(oq)
    (car_pin if carried else head_pin).append(bool(pins))
    (hoall_car if carried else hoall_head).append(hoall)
base = succ_closed and not st['change'] and len(eat) <= 3 and J != top
RJ = all(Jt[t] == J for t in eat)
CF3all = all(any(h[y] <= k + 1 and le[m.jn[D[t]][Pi]][y] for y in range(m.n)) for t in eat)
print('VERDICTS (True = the hypothesis holds and the conclusion fails, i.e. a counterexample):')
print('  OutputQ    (carried outputs at Q_t, >= 1 head output):', base and all(car_out) and any(head_out))
print('  OutputHead (carried HOall, >= 1 head HOall)          :', base and all(hoall_car) and any(hoall_head))
print('  OutputQJ   (OutputQ + J_t = J all edge atoms)         :', base and all(car_out) and any(head_out) and RJ)
print('  OutputQJ_min (the same, S min1)                       :', base and min1 and all(car_out) and any(head_out) and RJ)
print('  OneHead    (carried region-clean, >= 1 clean head)    :', base and not any(car_pin) and not all(head_pin))
print('  RunJoinEq  (carried region-clean, some J_t != J)      :', base and not any(car_pin) and not RJ)
print('  PlaneCap CF_R (min1, carried region-clean, not CF3)  :', base and min1 and not any(car_pin) and not CF3all)
print('  PlaneCapJ CF_J (min1, carried outputs, RJ, not CF3)  :', base and min1 and all(car_out) and RJ and not CF3all)
print('  hypothesis worlds: carried-out', base and all(car_out), '| carried-region', base and not any(car_pin), '| RJ', RJ)
