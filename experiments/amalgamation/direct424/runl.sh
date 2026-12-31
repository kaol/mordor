cd /home/user/mordor/experiments/amalgamation/direct424
for q in "$@"; do LEAST=$q python3 bk423.py gl_U7_R5_s5.json HJ2 HU1 bm_HJ2_U7R5_L$q.json > rb_HJ2_U7R5_L$q.txt 2>&1; done
