"""SAMPLES ONLY. For stored models (no S recorded), evaluate vrf403's statements on candidate cycle sets: the core of
all rows and the core of each row's forward closure."""
import json, sys, importlib.util, tempfile, os
spec = importlib.util.spec_from_file_location('v', os.path.join(os.path.dirname(__file__), 'vrf403.py')); V = importlib.util.module_from_spec(spec); spec.loader.exec_module(V)
for path in sys.argv[1:]:
    ms = json.load(open(path)); ms = ms if isinstance(ms, list) else [ms]
    for mi, m in enumerate(ms):
        tmp = tempfile.mktemp(suffix='.json')
        json.dump({'sets': m['sets'], 'F': m['F'], 'k': 2, 'S': []}, open(tmp, 'w'))
        # get rows/edges via a probe call with empty S
        sets = m['sets']; F = m['F']; n = len(sets)
        le = [[(sets[i] & sets[j]) == sets[i] for j in range(n)] for i in range(n)]
        h = [None] * n
        for i in sorted(range(n), key=lambda i: bin(sets[i]).count('1')):
            bl = [j for j in range(n) if le[j][i] and j != i]; h[i] = 0 if not bl else 1 + max(h[j] for j in bl)
        top = max(range(n), key=lambda i: h[i])
        def lam(q):
            w = top
            for _ in range(n + 1):
                if h[w] <= 3: return w
                w = F[q][w]
        rows = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
        E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
        def core(Vs):
            Vs = set(Vs)
            while True:
                T = {c for c in Vs if any(e in Vs for e in E[c])}
                if T == Vs: return Vs
                Vs = T
        cands = {frozenset(core(rows))}
        for c in rows:
            R = {c}; fr = [c]
            while fr:
                x = fr.pop()
                for e in E[x]:
                    if e not in R: R.add(e); fr.append(e)
            cands.add(frozenset(core(R)))
        out = []
        for S in cands:
            if not S: continue
            json.dump({'sets': sets, 'F': F, 'k': 2, 'S': sorted(S)}, open(tmp, 'w'))
            r = V.check(tmp, quiet=True)
            out.append((len(S), r['HU1'], r['J'], r['hp'], r['Fbp'], r['CC1'], r['CC2'], r['UStage2'], r['JFlat'], r['Jtop']))
        os.remove(tmp)
        print(path.split('/')[-1], mi, sorted(set(out))[:6])
