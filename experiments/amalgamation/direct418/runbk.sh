cd /home/user/mordor/experiments/amalgamation/direct418
L=$1; T=$2; shift 2
for a in "$@"; do c=${a%%:*}; f=${a#*:}; python3 bk418.py $L.json $c $f bk_${c}_${f}_$T.json > rbk_${c}_${f}_$T.txt 2>&1; done
