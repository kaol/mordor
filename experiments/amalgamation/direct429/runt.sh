cd /home/user/mordor/experiments/amalgamation/direct429
for F in "$@"; do python3 ../brief428/probes/enc428.py gl_U7_R3_s4.json $F t_${F}_72.json > rt_${F}_72.txt 2>&1; done
