#!/bin/bash
# ablation of the world on one lattice: column CY under each flag set
LAT=$1; shift
for fl in "$@"; do
  python3 ../../probes/bk417.py $LAT CY $fl m_${fl}_${LAT} 2>&1 | grep -E "RESULT|replay|R1 =" 
done
