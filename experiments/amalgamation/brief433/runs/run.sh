#!/bin/bash
# usage: run.sh TAG LATTICE FLAGS [SYMW]   -> log r_TAG.txt, model m_TAG.json
TAG=$1; LAT=$2; FL=$3; SYM=$4
cd /home/user/mordor/experiments/amalgamation/brief433/runs
SYMW=$SYM timeout 7200 python3 ../probes/enc433.py $LAT $FL m_$TAG.json > r_$TAG.txt 2>&1
echo "DONE $TAG" >> r_$TAG.txt
