# Briefer (samples only): census of stored 2-cycle models by world, and anatomy of the frontier of each 2-cycle.
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run53/brief/probes')
from mod import M
ms = json.load(open(sys.argv[1]))
cnt = collections.Counter(); rows = []
for r in ms:
    m = M(r['sets'], r['F'])
    if not m.base(): cnt['notbase'] += 1; continue
    w0 = m.W0(); nf = m.nofix(); wb = m.Wb(); wbn = m.Wb(cg=False)
    cnt[('W0' if w0 else '-') + ('NF' if nf else '-') + ('Wb' if wb else ('Wb-cg' if wbn else '-'))] += 1
    rows.append((r['src'], w0, nf, wb, wbn, m.n, m.h[m.top]))
print(cnt)
json.dump(rows, open(sys.argv[2], 'w'))
