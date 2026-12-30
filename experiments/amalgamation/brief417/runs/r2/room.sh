#!/bin/bash
# room push: for each lattice, column CY under each flag set (models saved on SAT)
FLAGS=$1; shift
for L in "$@"; do
  for fl in $(echo $FLAGS | tr ',' ' '); do
    python3 ../../probes/bk417.py $L.json CY $fl m_${fl}_${L}.json 2>&1 | grep -E "bk417|RESULT|replay|R1 ="
  done
done
