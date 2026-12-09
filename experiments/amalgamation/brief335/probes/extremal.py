# Brief run 34 (SAMPLES ONLY; a False is a definitional refutation by a stored W0 model):
# audit of extremal-row certificates over Z \ {bot} (and over colours), all sinks ignored.
# For each selector, "all" = every selected row is Cert1, "some" = some selected row is Cert1.
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief332/probes'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from mdl import M

def sel_ext(xs, key, maxi):
    if not xs: return []
    v = [key(x) for x in xs]; b = max(v) if maxi else min(v)
    return [x for x, k in zip(xs, v) if k == b]

def sel_order(m, xs, f, maxi):          # rows whose f-value is maximal / minimal in the LATTICE order among {f(y)}
    le = m.le; vals = {x: f(x) for x in xs}
    if maxi: return [x for x in xs if not any(le[vals[x]][vals[y]] and vals[x] != vals[y] for y in xs)]
    return [x for x in xs if not any(le[vals[y]][vals[x]] and vals[x] != vals[y] for y in xs)]

def run(r):
    m = M(r['sets'], r['F']); h = m.h
    R = [x for x in m.Z if x != m.bot]; R2 = [x for x in R if h[x] == 2]; C = m.cols()
    out = {}
    fams = {'Z': R, 'Z2': R2, 'Col': C}
    keys = {'lidx': lambda x: m.lidx(x), 'hU': lambda x: h[m.U(x)], 'hlam': lambda x: h[m.lam(x)]}
    for fn, xs in fams.items():
        for kn, k in keys.items():
            for mx in (True, False):
                s = sel_ext(xs, k, mx); tag = '%s_%s%s' % (fn, 'max' if mx else 'min', kn)
                out[tag + '_all'] = bool(s) and all(m.cert1(x) for x in s)
                out[tag + '_some'] = any(m.cert1(x) for x in s)
        for mx in (True, False):
            for on, f in (('U', m.U), ('lam', m.lam)):
                s = sel_order(m, xs, f, mx); tag = '%s_%s%s' % (fn, 'Omax' if mx else 'Omin', on)
                out[tag + '_all'] = bool(s) and all(m.cert1(x) for x in s)
                out[tag + '_some'] = any(m.cert1(x) for x in s)
    # global UFix audit: some colour c with a Cert1 row below U_c, c NOT mu-fixed
    fx = m.fixset()
    out['UCert_nonfixed'] = any(m.le[z][m.U(c)] for c in C if c not in fx for z in R if m.cert1(z))
    # every colour c: some Cert1 row below U_c (universal) / below lam(c)
    out['UCert_every'] = all(any(m.le[z][m.U(c)] for z in R if m.cert1(z)) for c in C)
    return out

if __name__ == '__main__':
    pool = json.load(open(sys.argv[1])); cnt = collections.Counter(); first = {}
    for i, r in enumerate(pool):
        for k, v in run(r).items():
            cnt[k, v] += 1
            if not v and k not in first: first[k] = (i, r['src'], len(r['sets']))
    keys = sorted({k for k, _ in cnt})
    for k in keys: print('%-24s true %4d false %4d  first false: %s' % (k, cnt[k, True], cnt[k, False], first.get(k)))
