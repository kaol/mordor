cd /home/user/mordor/experiments/amalgamation/direct414
L=$1; T=$2
for F in OAF OAF,HOco OAF,HOna; do G=$(echo $F | tr ',' '_'); python3 desc414b.py $L.json HU0,JNT,CLOSED,$F NAF m_desc414b_NAF_${G}_$T.json > r_desc414b_NAF_${G}_$T.txt 2>&1; done
