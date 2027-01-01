cd /home/user/mordor/experiments/amalgamation/direct429
for F in "$@"; do timeout 3000 python3 enc429t.py gl_U7_R3_s4.json $F t_${F}_72.json > rt_${F}_72.txt 2>&1; done
