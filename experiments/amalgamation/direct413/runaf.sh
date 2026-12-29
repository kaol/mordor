cd /home/user/mordor/experiments/amalgamation/direct413
for P in "gl_U8_R4_s3 U8R4" "sm_U7_R2_s13 g56" "gl_U8_R2_s1 U8R2"; do set -- $P; python3 desc413b.py $1.json HU0,HO,JNT,CLOSED NAF m_desc413_NAF_$2.json > r_desc413_NAF_closed_$2.txt 2>&1; done
