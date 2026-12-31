cd /home/user/mordor/experiments/amalgamation/direct419
L=$1; T=$2; shift 2
for F in "$@"; do python3 ${ENC:-enc419.py} $L.json $F m_${F}_$T.json > r_${F}_$T.txt 2>&1; done
