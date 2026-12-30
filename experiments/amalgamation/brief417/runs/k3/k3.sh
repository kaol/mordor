#!/bin/bash
L=$1; shift
for fl in "$@"; do K=3 python3 -u ../../probes/bk417.py $L.json CY $fl m_k3_${fl}_${L}.json 2>&1 | grep --line-buffered -E "RESULT|replay|R1 ="; done
