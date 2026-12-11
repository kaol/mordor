"""Builds probes/sc2.py from probes/sc.py by anchored patches (each anchor must match exactly once).
New column MCc (the repaired lead, CHORDLESS MeetCycle):
  MCc  SAT = a CHORDLESS simple cycle (no edge c_i -> c_j between cycle rows except c_i -> c_{i+1}) with HT at its meet
       (no world). A shortest directed cycle is chordless, so MCc unsat excludes every cycle whose rows' meets satisfy HT.
  Calibrated mutant on the same corpus: MC (chords allowed), REFUTED by cex/b42_meetcycle_k2_h8_w8.json, and MCm.
Replay adds: no chord among the cycle's rows (recomputed edges).  Run once: python3 make_sc2.py"""
import os
here = os.path.dirname(os.path.abspath(__file__))
s = open(os.path.join(here, 'sc.py')).read()
def patch(s, old, new):
    assert s.count(old) == 1, ('anchor count', s.count(old), old[:60])
    return s.replace(old, new)
s = patch(s, '"""Brief run 42 (sc.py = cc2.py + SIMPLE-CYCLE columns).',
          '"""Brief run 42 sc2.py = sc.py + column MCc: SAT = a CHORDLESS simple cycle with HT at its meet (no world);\n'
          'mutants MC (chords allowed; refuted, cex/b42_meetcycle_k2_h8_w8.json) and MCm.\n'
          'Brief run 42 (sc.py = cc2.py + SIMPLE-CYCLE columns).')
s = patch(s, "    if col in ('SCC', 'MC', 'MC4'):\n        M = min(len(rowsk), 10)",
          "    if col in ('SCC', 'MC', 'MC4', 'MCc'):\n        M = min(len(rowsk), 10)")
s = patch(s, "        if col == 'SCC':\n            for t in lows: add([In(q) for q in rowsk if not le[t][q]])\n",
          "        if col == 'MCc':\n"
          "            for p in range(M):\n"
          "                for q in rowsk:\n"
          "                    for r in rowsk:\n"
          "                        if r == q: continue\n"
          "                        if p + 1 < M: add([-Pp(p, q), -In(r), -E(q, r), -Us(p + 1), Pp(p + 1, r)])\n"
          "                        add([-Pp(p, q), -In(r), -E(q, r)] + ([Us(p + 1)] if p + 1 < M else []) + [Pp(0, r)])\n"
          "        if col == 'SCC':\n            for t in lows: add([In(q) for q in rowsk if not le[t][q]])\n")
s = patch(s, "    if col in ('SCC', 'MC', 'MC4'):\n        cyc = []",
          "    if col in ('SCC', 'MC', 'MC4', 'MCc'):\n        cyc = []")
s = patch(s, "    if col in ('SCC', 'MC', 'MC4'):\n        assert cyc and",
          "    if col in ('SCC', 'MC', 'MC4', 'MCc'):\n        assert cyc and")
s = patch(s, "        assert all(cyc[(i + 1) % len(cyc)] in E[cyc[i]] for i in range(len(cyc))), 'cycle edges'\n",
          "        assert all(cyc[(i + 1) % len(cyc)] in E[cyc[i]] for i in range(len(cyc))), 'cycle edges'\n"
          "        if col == 'MCc': assert all(cyc[j] not in E[cyc[i]] for i in range(len(cyc)) for j in range(len(cyc)) if j != (i + 1) % len(cyc)), 'chordless'\n")
s = patch(s, "'| SAT of SCC refutes SimpleCycleCover; SAT of MC/MC4 refutes MeetCycle; SCCm/MCm = closed-set mutants'",
          "'| SAT of MCc refutes ChordlessMeetCycle; SAT of MC = chorded cycle with HT at meet (refuted relative); MCm = closed-set mutant'")
s = patch(s, "json.dump(models, open('sc_'", "json.dump(models, open('sc2_'")
open(os.path.join(here, 'sc2.py'), 'w').write(s)
print('wrote sc2.py')
