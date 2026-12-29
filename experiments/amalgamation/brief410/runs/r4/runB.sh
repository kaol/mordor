#!/bin/bash
# Run 4 stream B (lead, gl_U8_R4_s3): candidate A2 / AllLow under HU0 and HO, with the HOtop mutant
P=/home/user/mordor/experiments/amalgamation/brief410/probes/enc410.py
L=gl_U8_R4_s3.json
for spec in "HU0,HO NJOUT m_A2.json" "HU0,HOtop NJOUT m_A2mut.json" "HU0,HO NLOWA m_low.json" "HU0,HOtop NLOWA m_lowmut.json"; do
  set -- $spec
  echo "=== $1 $2"; s=$(date +%s); python3 $P $L $1 $2 $3 2>&1 | grep -E "RESULT|REPLAY|vars" | cut -c1-700; echo "wall $(( $(date +%s)-s ))s"
done
echo ALLDONE
