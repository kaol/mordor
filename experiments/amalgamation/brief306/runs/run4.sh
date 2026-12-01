#!/bin/bash
# Run 4 (programme 2): which W0 feature does hint (= UnivCol, by helly_landings) need?  SAT of nouniv = hint fails.
cd "$(dirname "$0")/r4"
export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
P=../../probes
C="closure 6 12 1 40 maxn 30"
for F in "" "TbM" "Zland" "DpS" "DpL" "TbM Zland"; do python3 $P/cg_copy.py nouniv $F $C; done
for F in "DpS" "DpL" "Dp"; do python3 $P/cg_copy.py vacw $F $C; done
