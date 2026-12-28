"""brief405 replay405.py: bank replay (exact per stored F; the set of stored F is a SAMPLE, never evidence).
For every bank model (and extra model files given on the command line) that is monotone, satisfies HU_1 (k = 2) and
carries a nonempty successor-closed set of rows, evaluate every statement of bf405.stats on every successor-closed S
(all of them when the maximal one has <= 16 rows).  Prints failures per statement and the room coordinates
(J = top?, p flat?, u height, b(u), crossing index).
usage: replay405.py [HU0] [files...]   (HU0: replay under HU_0 instead of HU_1)"""
import sys, glob, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bf405 import Model, load

args = sys.argv[1:]
world = 1
if args and args[0] == 'HU0': world = 0; args = args[1:]
files = args or sorted(f for f in glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json') if not f.endswith('index.json'))
KEYS = ['CC2', 'CC1', 'XS', 'XB', 'XA', 'JP0', 'JFn', 'U2T', 'PS2', 'U2', 'JS3', 'JS2', 'CB', 'CA']
fails = collections.defaultdict(list); nmod = 0; nS = 0; room = collections.Counter()
for f in files:
    for i, m in enumerate(load(f)):
        if 'F' not in m or m.get('k', 2) != 2: continue
        try:
            M = Model(m); M.setF(m['F'])
        except Exception as e:
            continue
        if not M.mono or not M.HU(world): continue
        if world == 0 and M.HU(1): continue
        Ss = M.sc_sets()
        if not Ss: continue
        nmod += 1
        seenJ = set()
        for S in Ss:
            st = M.stats(S)
            if st['J'] in seenJ: continue
            seenJ.add(st['J']); nS += 1
            room[('Jtop' if st['Jtop'] else 'Jne', 'pflat' if st['pflat'] else 'pNF', 'hu%d' % st['hu'],
                  'bu=top' if st['bu'] == M.top else ('buflat' if st['bu'] in M.flat else 'buNF'), 'cross%s' % st['cross'])] += 1
            for kk in KEYS:
                if not st[kk]: fails[kk].append((os.path.basename(f), i, list(S), st['J'], st['chain']))
print('world HU_%d: models %d, distinct (model, J) pairs %d' % (world, nmod, nS))
for kk in KEYS:
    print('%-4s failures %3d' % (kk, len(fails[kk])), fails[kk][:3])
print('room coordinates (J, p, h(u), b(u), crossing index):')
for r, c in sorted(room.items()): print('  ', c, r)
