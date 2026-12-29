#!/bin/bash
# Run 4 stream C (lead, gl_U8_R4_s3): closed-S form of B, its OAF-dropped relative, PJ under HU0 and HO
P=/home/user/mordor/experiments/amalgamation/brief410/probes/enc410.py
L=gl_U8_R4_s3.json
for spec in "HU0,JOUT,OAF,CLOSED NBJ m_Bc.json" "HU0,JOUT,OAF,CLOSED,PJ NBJ m_Bcp.json" "HU0,JOUT,CLOSED NBJ m_Bcmut.json" "HU0,HO NPJ m_pj.json" "HU0,HOtop NPJ m_pjmut.json"; do
  set -- $spec
  echo "=== $1 $2"; s=$(date +%s); python3 $P $L $1 $2 $3 2>&1 | grep -E "RESULT|REPLAY|vars" | cut -c1-700; echo "wall $(( $(date +%s)-s ))s"
done
echo ALLDONE
