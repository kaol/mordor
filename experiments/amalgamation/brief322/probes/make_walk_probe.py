"""Brief run 29: build walk_probe.py from uhb_probe.py @ 735fbeb (one-hot encoding).  Every anchor is asserted to match
exactly once.  Changes: NoFix / noKedge / noSelfStar become guarded clauses (assumption literals gNF, gNK, gNSS); the
UHB frontier section is replaced by the self-colour-walk encodings; a definitional replay `wreplay`; lattices solved
in a fork pool (`jobs J`, one invocation)."""
import sys, os, re
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'uhb_probe.py')).read()
def rep(old, new):
    global src
    assert src.count(old) == 1, ('anchor count', src.count(old), old[:80]); src = src.replace(old, new)
def cut(a, b, new):                                          # replace [a, b) ; both anchors unique
    global src
    assert src.count(a) == 1 and src.count(b) == 1, (a[:60], b[:60]); i, j = src.index(a), src.index(b); assert i < j
    src = src[:i] + new + src[j:]
HDR = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'walk_header.txt')).read()
rep('r"""§34.3z³¹³ (worker)', 'r"""' + HDR + '\n(base) §34.3z³¹³ (worker)')
rep("    for li_, L in enumerate(lattices(args)):\n",
    "    LATS[:] = [L for L in lattices(args) if not (L.rank[L.top] < 3 or (maxn and L.n > maxn))]\n"
    "    print(f'{len(LATS)} lattices after filters; jobs {JOBS}', flush=True)\n"
    "    def _one(li_):\n        L = LATS[li_]; loc = collections.Counter(); dmp = collections.defaultdict(list)\n")
rep("        if h[top] < 3 or (maxn and n > maxn): continue\n", "")
rep("            for p in (low if 'noNF' not in DROP else []): add([-Z(q), -lam(q, p), Z(p), -f(bot, p, q)])",
    "            for p in low: add([-v('gNF'), -Z(q), -lam(q, p), Z(p), -f(bot, p, q)])          # NoFix (guard gNF)")
rep("""            if NSS:                                          # noSelfStar: no star at the landing of a self-colour
                for c in atoms:
                    if le[c][m]: add([-v('stF', m), -col[c], -lam(c, m)])""",
"""            for c in atoms:                                  # noSelfStar (guard gNSS)
                if le[c][m]: add([-v('gNSS'), -v('stF', m), -col[c], -lam(c, m)])""")
rep("""        if NKE:                                              # noKedge: no actually-bad pair is a K-edge
            for c, c2 in itertools.combinations(atoms, 2): add([-bad[c, c2], -RB(c, c2)]); add([-bad[c, c2], -RB(c2, c)])""",
"""        for c, c2 in itertools.combinations(atoms, 2):        # noKedge (guard gNK)
            add([-v('gNK'), -bad[c, c2], -RB(c, c2)]); add([-v('gNK'), -bad[c, c2], -RB(c2, c)])""")
WALK = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'walk_enc.txt')).read()
cut("        # frontier flags: inner(z) forced", "        GU = dict(V0=['H']", WALK)
rep("        GU = dict(V0=['H'], UHB=['H', 'B'], UHH=['H', 'I'], UHL=['H', 'E'], SCL=['H', 'S'], DD=['H', 'J', 'P'], DJ=['H', 'J'], DPL=['H', 'P'], KS=['H', 'Kj', 'St'], KJ=['H', 'Kj'], SL=['H', 'St'], K123=['H', 'Kz'], KX=['H', 'Kx'])",
    "        GU = WGU; GL = lambda k: G[k] if k in G else v('g' + k)")
rep("r = S.solve(assumptions=[G[k] for k in GU[cname]])", "r = S.solve(assumptions=[GL(k) for k in GU[cname]])")
rep("rp = replay(L, F, NSB, SB, WP, NST, NKE, NSF, NSS); assert rp['W'] and rp[cname], ('SAT/replay mismatch', cname, rp)",
    "rp = wreplay(L, F, cname); assert rp['ok'], ('SAT/replay mismatch', cname, rp)")
rep("tot[cname]['SAT'] += 1; dump[cname].append(dict(sets=L.S, F=F, viol=rp['viol'], bad=rp['bad']))",
    "loc[cname, 'SAT'] += 1; dmp[cname].append(dict(sets=L.S, F=F, info=rp['info']))")
rep("row.append(f'{cname}:SAT({dt:.0f}s viol {rp[\"viol\"]})')", "row.append(f'{cname}:SAT({dt:.0f}s {rp[\"info\"]})')")
rep("tot[cname]['UNSAT'] += 1;", "loc[cname, 'UNSAT'] += 1;")
rep("        print(f'  #{li_} n={n} H={L.height} enc {time.time() - t0:.0f}s ' + ' '.join(row), flush=True)\n",
    "        return (f'  #{li_} n={n} H={L.height} enc {time.time() - t0:.0f}s ' + ' '.join(row), loc, dmp)\n"
    "    global _ONE; _ONE = _one\n"
    "    import multiprocessing as mp\n"
    "    with mp.get_context('fork').Pool(JOBS) as pool:\n"
    "        for line, loc, dmp in pool.imap(_call, range(len(LATS))):\n"
    "            print(line, flush=True)\n"
    "            for (c_, k_), x_ in loc.items(): tot[c_][k_] += x_\n"
    "            for c_, ms_ in dmp.items(): dump[c_].extend(ms_)\n")
rep("    assert all(c in ('V0', 'UHB', 'UHH', 'UHL', 'SCL', 'DD', 'DJ', 'DPL', 'KS', 'KJ', 'SL', 'K123', 'KX') for c in COLS)",
    "    assert all(c in WGU for c in COLS), COLS\n    for c in COLS: print(f'  {c}: guards {WGU[c]} | {WDOC[c]}', flush=True)")
rep("    if 'maxn' in args: i = args.index('maxn'); maxn = int(args[i + 1]); args = args[:i] + args[i + 2:]",
    "    if 'maxn' in args: i = args.index('maxn'); maxn = int(args[i + 1]); args = args[:i] + args[i + 2:]\n"
    "    global JOBS\n    if 'jobs' in args: i = args.index('jobs'); JOBS = int(args[i + 1]); args = args[:i] + args[i + 2:]")
rep("json.dump(ms, open(f'uhb_{c}_", "json.dump(ms, open(f'walk_{c}_")
rep("print(f'uhb_probe {COLS}", "print(f'walk_probe (uhb_probe @ 735fbeb + brief run 29) drop {sorted(DROP)} {COLS}")
rep("    assert args[0] != 'planted' or len(args) == 6, ('unknown arguments', args)",
    "    assert args[0] not in ('planted', 'poly') or len(args) == 6, ('unknown arguments', args)")
REPLAY = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'walk_replay.txt')).read()
rep("def main():\n", REPLAY + "\ndef main():\n")
open(sys.argv[1], 'w').write(src); print('wrote', sys.argv[1])
