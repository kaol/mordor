"""brief417 desctop417.py (samples only): y* = last nonzero point of row bot's descent from top (so F(bot, y*) = bot,
y* in R_1 when a(bot) = bot). Reports h(a(y*)) and whether y* is a FlatGfp witness; also the whole row-bot descent."""
import sys
exec(open(__file__.replace('desctop417.py', 'vrf417.py')).read().split("print('lattice ok")[0])
dd = [top]
while dd[-1] != bot and len(dd) <= n:
    nx = F[bot][dd[-1]]
    if nx == dd[-1]: break
    dd.append(nx)
ys = dd[-2] if dd[-1] == bot and len(dd) >= 2 else None
print(sys.argv[1].split('/')[-1], 'row-bot descent', [(x, h[x]) for x in dd], 'y*', ys, 'a(y*)', None if ys is None else (A[ys], h[A[ys]]), 'WITNESS' if ys is not None and h[A[ys]] >= K + 2 else 'no')
