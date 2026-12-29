#!/bin/bash
# Run 4 stream A (lead, gl_U8_R4_s3): candidate B and its JOut-only mutant
P=/home/user/mordor/experiments/amalgamation/brief410/probes/enc410.py
L=gl_U8_R4_s3.json
for spec in "HU0,JOUT,OAF NBJ m_B.json" "HU0,JOUT NBJ m_Bmut_jout.json" "HU0,JOUT,OAF NONE v_jo.json"; do
  set -- $spec
  echo "=== $1 $2"; s=$(date +%s); python3 $P $L $1 $2 $3 2>&1 | grep -E "RESULT|REPLAY|vars" | cut -c1-700; echo "wall $(( $(date +%s)-s ))s"
done
echo ALLDONE
