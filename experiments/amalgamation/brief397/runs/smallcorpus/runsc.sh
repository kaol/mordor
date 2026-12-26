#!/bin/bash
export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
P=/home/user/mordor/experiments/amalgamation/brief397/probes
D=/home/user/mordor/experiments/amalgamation/direct391
for f in abs397_*.json; do
  for al in NCPRh NCSNQ NCSNQt; do
    r=$(NPROC=1 timeout 1200 python3 $P/ej412.py 2 $al file $f variants N= 2>&1 | grep -E "#0 n=|Error|assert" | head -2 | tr '\n' ' ')
    echo "$f ej412 $al :: $r"
  done
  for al in NC3 OH1; do
    r=$(timeout 1200 python3 $D/cc402.py 2 $al none file $f 2>&1 | grep -E "#0 n=|Error|assert" | head -2 | tr '\n' ' ')
    echo "$f cc402 $al :: $r"
  done
done
echo SCDONE
