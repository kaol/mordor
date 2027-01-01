cd /home/user/mordor/experiments/amalgamation/direct429
L=$1; T=$2
timeout 6000 python3 enc429t.py $L.json SC+JTOP+XT+JSU t_XT_$T.json > rt_XT_$T.txt 2>&1
timeout 6000 python3 bk429.py $L.json TCX XT b_TCX_XT_$T.json > rb_XT_$T.txt 2>&1
timeout 3000 python3 enc429t.py $L.json SC+JTOP+HU0+JSU t_HU0_$T.json > rt_HU0_$T.txt 2>&1
