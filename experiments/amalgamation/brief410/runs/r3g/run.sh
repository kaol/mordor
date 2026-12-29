#!/bin/bash
# Run 3 (lead group, gen28)
P=/home/user/mordor/experiments/amalgamation/brief410/probes/enc410.py
L=lat_gen28.json
for spec in "HU0,JOUT,OAF NONE v_jo.json" "HU0,JOUT,OAF NBJ m_B.json" "HU0,JOUT NBJ m_Bmut_jout.json" "HU0,OAF NBJ m_Bmut_oaf.json" "HU0,HO NJOUT m_A2.json" "HU0,HOtop NJOUT m_A2mut.json" "HU0,HO NLOWA m_low.json" "HU0,HOtop NLOWA m_lowmut.json"; do
  set -- $spec
  echo "=== $1 $2"; s=$(date +%s); python3 $P $L $1 $2 $3 2>&1 | grep -E "RESULT|REPLAY|SAT means|vars" | cut -c1-600; echo "wall $(( $(date +%s)-s ))s"
done
echo ALLDONE
