export PYTHONPATH=/home/user/mordor/experiments/amalgamation/brief412/probes
for L in lat_gen28 gl_U8_R4_s3 gl_U8_R2_s1 gl_U7_R3_s4 gl_U8_R3_s2 gl_U8_R5_s6 gl_U7_R8_s8; do
  echo "== $L"; python3 ../../probes/desc412.py $L.json HU0,HO,JNT NONE v_$L.json 2>&1 | grep -E "^# desc|vars|RESULT|REPLAY" | cut -c1-900
done
