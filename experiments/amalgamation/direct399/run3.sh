export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
for f in $@; do
  r=""
  for a in NCQM NCSF NCSFe NCQE; do
    x=$(NPROC=1 timeout 1500 python3 /home/user/mordor/experiments/amalgamation/direct399/ej414.py 2 $a file $f variants N= 2>&1 | grep -o 'NCH0:[a-zA-Z]*\|Error.*\|assert.*' | head -1)
    r="$r $a=${x#NCH0:}"
  done
  echo "$(basename $f) ::$r"
done
