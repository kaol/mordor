"""Second definitional replay (mdl.py, independent of walk_probe.wreplay) of the banked brief-29 models."""
import sys, json, glob, mdl
for fn in sorted(glob.glob(sys.argv[1] + '/b29_*.json')):
    d = json.load(open(fn)); M = mdl.Mdl(d['sets'], d['F'])
    nodes = [c for c in M.cols if M.self_(c) and M.lam(c) in M.Z]
    E = {c: [t for t in nodes if t != c and t in M.wits(M.lam(c))] for c in nodes}
    p2 = [(a, b, c) for a in nodes for b in E[a] for c in E[b] if c not in (a, b)]
    selfwit_fail = [c for c in nodes if not M.star(M.lam(c)) and not any(M.self_(t) for t in M.wits(M.lam(c)))]
    print(fn.split('/')[-1], 'minimal(noNF)', M.minimal(noNF=True), 'NoFix', not any(M.fixed(q) for q in M.atoms),
          'kedge_bad', bool(M.kedge_bad()), 'nodes', nodes, '2-walks', p2, 'SelfWit fails at', selfwit_fail,
          'stars at nodes', [c for c in nodes if M.star(M.lam(c))])
