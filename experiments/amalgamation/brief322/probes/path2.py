"""samples only: show stored models with a 2-edge witness walk."""
import sys, json, glob, hashlib, mdl, anat
files = []
for pat in sys.argv[1:]: files += glob.glob(pat, recursive=True)
seen = set(); k = 0
for fn in sorted(set(files)):
    try: data = json.load(open(fn))
    except Exception: continue
    if isinstance(data, dict): data = [data]
    if not isinstance(data, list): continue
    for d in data:
        if not isinstance(d, dict) or 'F' not in d or 'sets' not in d: continue
        try:
            F = d['F'] if isinstance(d['F'], list) else json.loads(d['F'])
            key = hashlib.md5(json.dumps([d['sets'], F]).encode()).hexdigest()
            if key in seen: continue
            seen.add(key); M = mdl.Mdl(d['sets'], F)
        except Exception: continue
        n, le, h, bot, phi = M.n, M.le, M.h, M.bot, M.phi
        if h[M.top] < 3 or any(y != bot and le[y][phi[y]] for y in range(n)) or any(h[y] > 2 for y in M.Z): continue
        try: nodes = [c for c in M.cols if M.lam(c) is not None and le[c][M.lam(c)] and M.lam(c) in M.Z]
        except Exception: continue
        E = {c: [t for t in nodes if t != c and t in M.wits(M.lam(c))] for c in nodes}
        p2 = [(a, b, c) for a in nodes for b in E[a] for c in E[b] if c != a]
        if p2:
            print(fn[-50:], 'paths', p2, 'minimal', M.minimal(noNF=True), 'NF', not any(M.fixed(q) for q in M.atoms))
            anat.show(M)
            for c in nodes:
                m = M.lam(c); print(f'    row of line {anat.nm(M,m)}: lam={anat.nm(M, M.lam(m))} i(c)={M.li(c)} i(m)={M.li(m)}')
