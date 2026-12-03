"""samples only: witness types at non-star self-colour landings in Z."""
import sys, mdl, collections
cnt = collections.Counter()
for fn in sys.argv[1:]:
    for M in mdl.load(fn):
        if not M.minimal(noNF=True): cnt['notmin'] += 1; continue
        fx = [q for q in M.atoms if M.fixed(q)]
        kb = M.kedge_bad()
        for c in M.cols:
            if M.self_(c) and M.lam(c) in M.Z:
                m = M.lam(c)
                if M.star(m): cnt['star'] += 1; continue
                for t in M.wits(m):
                    ty = ('fixed' if M.fixed(t) else ('selfexit' if M.self_(t) and M.exit_(t) else ('selfZ' if M.self_(t) else ('nonself-exit' if M.exit_(t) else 'nonself-Z'))))
                    cnt[(f'NF={not fx}', f'kedgebad={bool(kb)}', ty)] += 1
print(cnt)
