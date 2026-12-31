cd /home/user/mordor/experiments/amalgamation/direct422
L=$1; T=$2; shift 2
for CF in "$@"; do C=${CF%%:*}; F=${CF#*:}; python3 bk422b.py $L.json $C "$F" bbm_${C}_${F}_$T.json > rbb_${C}_${F}_$T.txt 2>&1; done
