#!/bin/bash
# vacuity checks (hypothesis alone; not counted against the run budget): room for >= 3 atoms below a row of S
P=/home/user/mordor/experiments/amalgamation/brief410/probes/enc410.py
for L in m3_U9_R8_s2 m3_U10_R8_s2 m3_U9_R12_s2 m3_U9_R12_s1; do
 for fl in HU0,CLOSED,A3 HU0,HO,CLOSED,A3; do
  echo "=== $L $fl NONE"; s=$(date +%s); timeout 900 python3 $P $L.json $fl NONE v_${L}_${fl//,/_}.json 2>&1 | grep -E "RESULT|REPLAY" | cut -c1-500; echo "wall $(( $(date +%s)-s ))s"
 done
done
echo ALLDONE
