"""samples only: the self-colour walk digraph. Nodes: self-colours with landing in Z. c -> t for every witness t of lam(c)
that is itself such a node (case A). Report cycles, case-B witnesses, and whether every non-star node reaches a star."""
import sys, mdl, collections, json
cnt = collections.Counter(); ex = []
for fn in sys.argv[1:]:
    for d in json.load(open(fn)):
        M = mdl.Mdl(d['sets'], d['F'])
        if any(M.fixed(q) for q in M.atoms): continue
        nodes = [c for c in M.cols if M.self_(c) and M.lam(c) in M.Z]
        star = {c: M.star(M.lam(c)) for c in nodes}
        E = {c: [] for c in nodes}; caseB = collections.Counter(); other = collections.Counter()
        for c in nodes:
            if star[c]: continue
            for t in M.wits(M.lam(c)):
                if t in E: E[c].append(t)
                elif M.self_(t): other['selfexit'] += 1
                else: caseB['B' + ('Z' if M.lam(t) in M.Z else 'X')] += 1
        # cycles via DFS
        col = {}; cyc = False
        def dfs(u):
            global cyc
            col[u] = 1
            for v in E[u]:
                if col.get(v) == 1: cyc = True
                elif v not in col: dfs(v)
            col[u] = 2
        for u in nodes:
            if u not in col: dfs(u)
        # does every node reach a star (along some path)?
        reach = {c for c in nodes if star[c]}; ch = True
        while ch:
            ch = False
            for c in nodes:
                if c not in reach and any(t in reach for t in E[c]): reach.add(c); ch = True
        # does every node reach a star along every path (all maximal walks end in stars)?
        allr = {c for c in nodes if star[c]}; ch = True
        while ch:
            ch = False
            for c in nodes:
                if c not in allr and E[c] and all(t in allr for t in E[c]) and len(M.wits(M.lam(c))) == len(E[c]): allr.add(c); ch = True
        cnt['models'] += 1; cnt['nodes'] += len(nodes); cnt['nonstar'] += sum(not s for s in star.values())
        cnt['cyc'] += cyc; cnt.update(caseB); cnt.update(other)
        cnt['all_reach_some'] += (reach == set(nodes)); cnt['all_reach_every'] += (allr == set(nodes))
        lens = []
        if cyc: ex.append(d)
print(cnt)
json.dump(ex, open('walk_cyc.json', 'w'))
