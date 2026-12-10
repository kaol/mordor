from lib import *
import collections
C = collections.Counter()
for M in load():
    c = Ctx(M)
    w = c.world(); d = c.diagfree()
    C[(M['k'], w, d, len(c.goods()) > 0)] += 1
print(C)
