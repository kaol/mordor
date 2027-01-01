cd /home/user/mordor/experiments/amalgamation/direct429
L=$1; T=$2
timeout 7000 python3 enc429t.py $L.json SC+JTOP+HU0+XT+JSU t_HX_$T.json > rt_HX_$T.txt 2>&1 &
timeout 7000 python3 bk429.py $L.json TCX HU0+XT b_TCX_HX_$T.json > rb_HX_$T.txt 2>&1
wait
