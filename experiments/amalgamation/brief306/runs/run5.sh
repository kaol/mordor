#!/bin/bash
# Run 5 (programme 3): PLS in the world W - NoFix - ColourGain - unboundedness (Tb at colour rows kept).  Worker encoding copy.
cd "$(dirname "$0")/r5"
export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
P=../../probes
python3 $P/cg_copy.py pls noCGc noNF noUnb planted 6 5 1 15 3
python3 $P/cg_copy.py plocal noCGc noNF noUnb planted 6 5 1 15 3
python3 $P/cg_copy.py pls noCGc noNF noUnb planted 8 4 2 15 3
python3 $P/cg_copy.py plocal noCGc noNF noUnb planted 8 4 2 15 3
python3 $P/cg_copy.py pls noCGc noNF noUnb planted 6 5 4 20 4
python3 $P/cg_copy.py pls noCGc noNF noUnb planted 10 4 3 10 3
