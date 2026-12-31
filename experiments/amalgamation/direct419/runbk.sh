cd /home/user/mordor/experiments/amalgamation/direct419
L=$1; T=$2; shift 2
for CF in "$@"; do C=${CF%%:*}; F=${CF#*:}; python3 ${BK:-bk419.py} $L.json $C $F bk_${C}_${F}_$T.json > rbk_${C}_${F}_$T.txt 2>&1; done
