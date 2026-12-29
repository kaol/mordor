#!/bin/bash
# Run 3 continued (lead group, gen28): closed-S B, PJ
P=/home/user/mordor/experiments/amalgamation/brief410/probes/enc410.py
L=lat_gen28.json
for spec in "HU0,JOUT,OAF,CLOSED NBJ m_Bc.json" "HU0,JOUT,CLOSED NBJ m_Bcmut.json" "HU0,HO NPJ m_pj.json" "HU0,HOtop NPJ m_pjmut.json"; do
  set -- $spec
  echo "=== $1 $2"; s=$(date +%s); python3 $P $L $1 $2 $3 2>&1 | grep -E "RESULT|REPLAY|vars" | cut -c1-600; echo "wall $(( $(date +%s)-s ))s"
done
echo ALLDONE
