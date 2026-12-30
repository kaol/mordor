cd /home/user/mordor/experiments/amalgamation/verdict417
L=$1; T=$2; shift 2
for F in "$@"; do python3 enc417.py $L.json $F m_${F}_$T.json > r_enc_${F}_$T.txt 2>&1; done
