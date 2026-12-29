export PYTHONPATH=/home/user/mordor/experiments/amalgamation/brief412/probes
for L in g_U7_R1_s31 g_U7_R1_s32 g_U7_R1_s33 g_U7_R1_s34 sm_U7_R2_s13; do
 for spec in "HU0,HOd,JNT NONE" "HU0,HOd NDC" "HU0,HOd NLP" "HU0,HOtop NLP"; do set -- $spec
  echo "== $L $1 $2"; timeout 900 python3 ../../probes/desc412.py $L.json $1 $2 d_${L}_$1_$2.json 2>&1 | grep -E "RESULT|REPLAY" | cut -c1-260
 done
done
