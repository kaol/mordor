#!/bin/bash
# Run 2 (room for NoTriangle-min / TriGamma, both encodings; theorem check after the Lean proof).
cd "$(dirname "$0")/r2"
export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
P=../../probes
for C in "planted 10 4 3 10 3" "planted 12 4 4 6 3" "planted 12 5 7 6 4" "planted 7 8 6 12 5" "tall 10 6 1 8" "tall 10 7 1 5" "tall 13 4 1 8" "tall 14 4 2 20 maxn 45"; do
  python3 $P/tri_gamma.py tri $C
  python3 $P/tri_gamma.py tri ZTP1 $C
  python3 $P/tri_gamma.py path $C
done
python3 $P/tri_free.py tri planted 10 4 3 10 3
python3 $P/tri_free.py path planted 10 4 3 10 3
python3 $P/tri_free.py tri planted 12 4 4 6 3
