"""samples only: rows of the lines along witness edges c => t (m = lam(c), m2 = lam(t)) and at star nodes."""
import sys, json, glob, hashlib, collections, mdl
files = []
for pat in sys.argv[1:]: files += glob.glob(pat, recursive=True)
seen = set(); cnt = collections.Counter()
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
        for c in nodes:
            m = M.lam(c); lm = M.lam(m)
            if M.star(m):
                cnt['star'] += 1; cnt['star: lam(m)<=m'] += lm is not None and le[lm][m]; cnt['star: lam(m)=m'] += lm == m
            else:
                cnt['nonstar'] += 1; cnt['nonstar: lam(m)<=m'] += lm is not None and le[lm][m]
            for t in nodes:
                if t != c and t in M.wits(m):
                    m2 = M.lam(t); cnt['edge'] += 1
                    im, im2 = M.li(m), M.li(m2)
                    if im is not None and im2 is not None:
                        cnt['i(m)>i(m2)'] += im > im2; cnt['i(m)=i(m2)'] += im == im2; cnt['i(m)<i(m2)'] += im < im2
                    ic, it = M.li(c), M.li(t)
                    cnt['i(m)-i(c) > i(m2)-i(t)'] += (im - ic) > (im2 - it) if im is not None and im2 is not None else 0
print(dict(cnt))
