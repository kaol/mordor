"""brief433 samples tool (NOT evidence): contradiction-mode anatomy of models with u not in R_2.
For each model: u, d, pins of d (columns B >= d, h(B) >= 4, F(d,B) <= d) with F(bot,B), B in U, B in R_2, B vs u, meet
with u, the b-route ascent of u, and flat points z with F(z,u) etc."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from lib433 import load_model, analyse
def bits(L, x): return bin(L.m['sets'][x])[2:].zfill(7)
for p in sys.argv[1:]:
    r = analyse(load_model(p)); L = r['L']; F, le, h, bot, top = L.F, L.le, L.h, L.bot, L.top
    u, d = r['u'], r['d']; R1, R2 = r['R'][1], r['R'][2]; U = set(r['U'])
    print('==', p.split('/')[-1], 'u', u, bits(L, u), 'h', h[u], 'd', d, bits(L, d), 'h', h[d], 'a(bot)', L.a(bot))
    asc = [bot]
    while F[asc[-1]][u] != asc[-1]: asc.append(F[asc[-1]][u])
    print('  b-ascent of u:', [(x, h[x], x in R1) for x in asc])
    print('  edge atoms', r['ci']['eatoms'], 'below u:', [t for t in r['ci']['eatoms'] if le[t][u]], 'd is edge atom:', d in r['ci']['eatoms'])
    print('  cycle', [(c, bits(L, c)) for c in r['ci']['seq']])
    for B in L.pins(d):
        print('  pin B', B, bits(L, B), 'h', h[B], 'F(bot,B)', F[bot][B], 'F(d,B)', F[d][B], 'B>=u', le[u][B], 'BinU', B in U,
              'BinR2', B in R2, 'b(B)', L.b(B), 'meet(B,u)', L.meet(B, u), 'h(meet)', h[L.meet(B, u)], 'join(B,u)', L.join(B, u), 'F(bot,join)', F[bot][L.join(B,u)])
    mins = [y for y in U if not any(le[z][y] and z != y for z in U)]
    print('  minimal U:', [(y, bits(L, y), h[y], y in R2) for y in mins])
    print('  U n R2 generators:', [y for y in r['UR2'] if not any(le[y][z] and z != y for z in r['UR2'])][:6])
