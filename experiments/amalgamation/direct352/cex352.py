# §352: smallest stored W(k) ∧ DiagFree models refuting EML / ExL (brute-force check via verify345.ctx), + samples of λ ∈ R_{k+1}.
import sys, json, glob, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
def info(M):
    c = ctx(M)
    if not (c['world'] and c['df']): return None
    F, h, top, k, R, le, A = c['F'], c['h'], c['top'], c['k'], c['R'], c['le'], c['A']
    lam = c['lam']; good = lambda g: le[g][A[g]] or g in c['desc'](g)
    Q = [q for q in R[k] if q != top and h[q] == k]; G = [q for q in Q if good(q)]
    lams = {q: lam(q) for q in Q}
    maxL = {lams[q] for q in Q if not any(lams[p] != lams[q] and le[lams[q]][lams[p]] for p in Q)}
    exL = {lams[q] for q in Q if lams[q] not in R[k]}
    EML = any(not any(lams[g] == l for g in G) for l in maxL)       # a maximal landing no good row lands at
    ExL = any(not any(lams[g] == l for g in G) for l in exL)        # an exiting landing no good row lands at
    return dict(n=c['n'], EML=EML, ExL=ExL, allR=all(lams[q] in R[k + 1] for q in Q), G=G, maxL=sorted(maxL), exL=sorted(exL), lams=lams)
if __name__ == '__main__':
    best = {}; st = collections.Counter(); seen = set()
    for fn in glob.glob('/home/user/mordor/experiments/amalgamation/**/*.json', recursive=True):
        if '/bank/' in fn: continue
        try: D = json.load(open(fn))
        except Exception: continue
        if isinstance(D, dict): D = [D]
        if not isinstance(D, list): continue
        for M in D:
            if not isinstance(M, dict) or 'F' not in M or 'sets' not in M or M.get('k', 0) < 2: continue
            key = (tuple(M['sets']), str(M['F']), M['k'])
            if key in seen: continue
            seen.add(key)
            try: I = info(M)
            except Exception: continue
            if I is None: continue
            st[('every on-time landing in R_{k+1}', I['allR'])] += 1
            for t in ('EML', 'ExL'):
                if I[t] and (t not in best or I['n'] < best[t][1]['n']): best[t] = (M, I)
    print(dict(st))
    for t, (M, I) in best.items():
        print(t, 'n', I['n'], 'k', M['k'], 'good', I['G'], 'maxL', I['maxL'], 'exL', I['exL'], 'lams', I['lams'])
        json.dump(dict(sets=M['sets'], F=M['F'], k=M['k']), open(f'cex_{t}.json', 'w'))
