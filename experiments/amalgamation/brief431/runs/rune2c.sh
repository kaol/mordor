cd /home/user/mordor/experiments/amalgamation/brief431/runs
for C in "$@"; do
  nm=$(echo $C | cut -d: -f1); pre=$(echo $C | cut -d: -f2)
  SYMV=$pre timeout 7000 python3 ../probes/bk431.py gl_U7_R5_s5.json U2X HU0+XE+XDA b_U2X_HU0XEXDA_128_$nm.json > rb_U2X_HU0XEXDA_128_$nm.txt 2>&1
  echo DONE > done_e2_128_$nm.txt
done
