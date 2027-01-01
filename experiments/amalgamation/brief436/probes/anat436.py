"""brief436 anatomy of the u-not-in-R_2 models (stored models; SAMPLES, not evidence).
For each model: the rows through d, their lines, predecessor lines, hingeTop(d, lam_c, lam_p), pair joins
lam_c v lam_c', the pins of d and where they sit; F(d, .) on the lines; closure of lam_p under F(d,.)."""
import sys
from lib436 import load, analyse


def main(paths):
    for p in paths:
        r = analyse(load(p))
        L = r['L']
        le, h, F = L.le, L.h, L.F
        S = lambda x: '{' + ''.join(str(i) for i in range(7) if L.sets[x] >> i & 1) + '}'
        d, u = r['d'], r['u']
        print('==', p.split('/')[-1], 'u', S(u), 'h(u)', h[u], 'd', S(d), 'u in R2', r['u_in_R2'], 'HU0', r['HU0'],
              'XE', r['XE'], 'HU1', r['HU1'])
        print('  cycle', ' -> '.join(S(c) for c in r['cyc']), ' lines', ' '.join(S(L.lam(c)) for c in r['cyc']))
        print('  edge atoms', [S(t) for t in r['edge_atoms']])
        print('  pins of d', [S(B) + ('' if h[B] == 4 else '^%d' % h[B]) for B in r['d_pins']],
              ' F(bot,B)', [S(F[L.bot][B]) for B in r['d_pins']])
        R = r['R']
        print('  R1 size', len(R[1]), 'R2 size', len(R[2]), 'b(u)', S(L.b(u)), 'a(d)', S(L.a(d)),
              'F(d,u)', S(F[d][u]), 'F(d,top)', S(F[d][L.top]))
        for c in r['rows_d']:
            p_ = r['pred'][c]
            e_ = [e for cc, e in [(x, y) for x, y in ((k, v) for k, v in zip(r['cyc'], r['cyc'][1:] + r['cyc'][:1]))] if cc == c][0]
            lc, lp, le_ = L.lam(c), L.lam(p_), L.lam(e_)
            T = L.hingeTop(d, lc, lp)
            Tn = L.hingeTop(d, lc, le_)
            # closure of lam_p under F(d,.): A <= F(d,A) v lam_p => A <= lam_p
            clp = all(le[A][lp] for A in range(L.n) if le[A][L.join(F[d][A], lp)])
            pin_in = [S(B) for B in r['d_pins'] if le[lc][B] and le[B][T]]
            print('   row', S(c), 'lam', S(lc), '| pred', S(p_), 'lam_p', S(lp), 'hingeTop(d,lc,lp)', S(T), 'h', h[T],
                  '| lam_p closed for d', clp, '| pins in region', pin_in,
                  '| succ', S(e_), 'hingeTop(d,lc,le)', S(Tn), 'F(d,lc)', S(F[d][lc]), 'F(d,lp)', S(F[d][lp]))
        rd = r['rows_d']
        for i in range(len(rd)):
            for j in range(i + 1, len(rd)):
                c, c2 = rd[i], rd[j]
                J = L.join(L.lam(c), L.lam(c2))
                print('   pair', S(c), S(c2), 'lam meet', S(L.meet(L.lam(c), L.lam(c2))), 'lam join', S(J), 'h', h[J],
                      'F(d,J)', S(F[d][J]), 'pin?', not L.ht(d, J) if h[J] >= 4 else '-')


if __name__ == '__main__':
    main(sys.argv[1:])
