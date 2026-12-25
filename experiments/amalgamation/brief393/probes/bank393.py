"""brief393 bank393.py (SAMPLES ONLY, not evidence): every chordless change-free cycle with exactly 3 edge atoms in
every stored k = 2 model (bank/*.json plus extra files given on argv). Per cycle: J != top, carried outputs at Q_t,
head outputs at Q_t, carried region pins, head region pins, J_t = J for all edge atoms (RJ), CF (D_t <= Pi for all
edge atoms), AF* (F(t,T*) <= F(bot,T*) v t, T* = T_joint). Reports the candidates:
  OutputQ   : J != top, carried outputs, >= 1 head output              (counterexample if all hold)
  OutputQJ  : OutputQ and RJ
  CF_J fail : J != top, carried outputs, RJ, some D_t not <= Pi
  CF_R fail : J != top, carried region-clean, some D_t not <= Pi
  RunJoinEq : J != top, carried region-clean, not RJ                   (counterexample)"""
import sys, glob, json
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief393/probes')
from lat393 import Model, simple_cycles, chordless
files = sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json')) + sys.argv[1:]
cnt = {}
for path in files:
    try:
        raw = json.load(open(path))
    except Exception:
        continue
    ms = raw if isinstance(raw, list) else [raw]
    for mi, md in enumerate(ms[:3]):
        if not isinstance(md, dict) or 'sets' not in md or md.get('k', 2) != 2 or len(md['sets']) < 20:
            continue
        try:
            m = Model(md)
        except AssertionError:
            continue
        seen = set()
        for cyc in simple_cycles(m, 9):
            if frozenset(cyc) in seen or not chordless(m, cyc):
                continue
            seen.add(frozenset(cyc))
            st = m.structure(cyc)
            if st['change'] or len(st['eat']) != 3:
                continue
            eat = st['eat']; J = st['J']; Pi = m.J(eat); F = m.F
            Jt = {t: m.J([m.lam(c) for c in cyc if m.le[t][c]]) for t in eat}
            Q = {t: m.least_prefixed(Jt[t], [t]) for t in eat}
            car = [x for x in st['tme'] if st['carried'][x]]; hd = [x for x in st['tme'] if not st['carried'][x]]
            co = all(m.output(e, t, Q[t]) for (c, e, t) in car)
            ho = [x for x in hd if m.output(x[1], x[2], Q[x[2]])]
            cpin = [x for x in car if m.region_pins(*x)]
            hpin = [x for x in hd if m.region_pins(*x)]
            RJ = all(Jt[t] == J for t in eat)
            CF = all(m.le[m.jn[F[t][Q[t]]][t]][Pi] for t in eat)
            T = m.least_prefixed(J, eat)
            AF = all(m.le[F[t][T]][m.jn[F[m.bot][T]][t]] for t in eat)
            tags = []
            if J != m.top and co and ho: tags.append('OutputQ-CEX')
            if J != m.top and co and ho and RJ: tags.append('OutputQJ-CEX')
            if J != m.top and co and RJ and not CF: tags.append('CF_J-fail')
            if J != m.top and not cpin and not CF: tags.append('CF_R-fail')
            if J != m.top and not cpin and not RJ: tags.append('RunJoinEq-CEX')
            if J != m.top and co: tags.append('carried-out-world')
            if J != m.top and not cpin: tags.append('carried-region-world')
            for tg in tags: cnt[tg] = cnt.get(tg, 0) + 1
            print(path.split('/')[-1], mi, cyc, 'J', J, 'top', m.top, 'Pi', Pi, 'Jt', Jt, 'Q', Q, 'carriedOut', co,
                  'headOut', [x[0:3] for x in ho], 'carriedPins', cpin, 'headPins', hpin, 'RJ', RJ, 'CF', CF, 'AF*', AF, 'T*', T, tags, flush=True)
print('COUNTS', cnt)
