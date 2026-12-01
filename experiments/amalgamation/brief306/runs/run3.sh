#!/bin/bash
# Run 3 (programme 3): PLS's minimal world, cf. sec. 305 for NoTriangle.  Copy of the worker's encoding (cg_copy.py).
cd "$(dirname "$0")/r3"
export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
P=../../probes
C="planted 6 5 1 15 3"
python3 $P/cg_copy.py pls noCGc noTbc noNF noUnb $C
python3 $P/cg_copy.py plocal noCGc noTbc noNF noUnb $C
python3 $P/cg_copy.py pls noTbc $C
python3 $P/cg_copy.py pls noNF $C
python3 $P/cg_copy.py pls noCGc $C
python3 $P/cg_copy.py pls noCGc noTbc noNF noUnb planted 8 4 2 15 3
