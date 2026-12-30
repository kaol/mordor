import json, sys
for p in sys.argv[1:]:
    d = json.load(open(p)); sets = [frozenset(i for i in range(64) if s >> i & 1) if isinstance(s, int) else frozenset(s) for s in d["sets"]]; n = len(sets)
    lt = [[sets[a] < sets[b] for b in range(n)] for a in range(n)]
    match = [-1] * n
    def aug(u, seen):
        for v in range(n):
            if lt[u][v] and not seen[v]:
                seen[v] = True
                if match[v] < 0 or aug(match[v], seen): match[v] = u; return True
        return False
    m = sum(aug(u, [False] * n) for u in range(n))
    # height via longest chain
    hh = {}
    order = sorted(range(n), key=lambda x: len(sets[x]))
    for x in order: hh[x] = max([hh[y] + 1 for y in range(n) if lt[y][x]], default=0)
    H = max(hh.values()); rows = sum(1 for x in range(n) if hh[x] == 2)
    print(p.split('/')[-1], 'n', n, 'H', H, 'width', n - m, 'height-2 elements', rows)
