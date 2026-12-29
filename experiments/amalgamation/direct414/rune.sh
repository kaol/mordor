cd /home/user/mordor/experiments/amalgamation/direct414
L=$1; T=$2; shift 2
for F in "$@"; do G=$(echo $F | tr ',' '_'); python3 desc414b.py $L.json HU0,JNT,CLOSED,$F NEF m_desc414b_NEF_${G}_$T.json > r_desc414b_NEF_${G}_$T.txt 2>&1; done
