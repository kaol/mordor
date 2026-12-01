#!/bin/bash
# Run 1 (sharpness batch, small corpora): which hypotheses does TriGamma use?  One run, capped at 25 min total.
cd "$(dirname "$0")/r1"
export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
P=../../probes
for C in "closure 6 12 1 40" "planted 6 5 1 15 3" "planted 8 4 2 15 3"; do
  for M in "tri" "tri noZT" "tri ZTJ" "tri ZTJ1" "tri ZTP" "tri ZTnJ" "path" "hint"; do
    python3 $P/tri_gamma.py $M $C
  done
done
python3 $P/tri_free.py tri closure 6 12 1 40
python3 $P/tri_free.py path closure 6 12 1 40
python3 $P/tri_free.py tri noZ planted 6 5 1 15 3
