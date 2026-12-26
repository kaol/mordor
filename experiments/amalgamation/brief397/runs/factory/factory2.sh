#!/bin/bash
# brief397 W_PC lattice factory: abstract hyp search -> lattice -> exact per-lattice searches (all F) of the lead family
export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
P=/home/user/mordor/experiments/amalgamation/brief397/probes
cd /home/user/mordor/experiments/amalgamation/brief397/runs/factory
for spec in "31 7" "32 7" "29 6" "30 6" "25 6" "24 6"; do
  set -- $spec
  timeout 1500 python3 $P/abs397.py $1 $2 hyp land,min1,Jne,u,mono1,rht_car1,rht_car2,rht_car3 > hyp_N$1_H$2.log 2>&1
  d=$(grep -o "dumped .*" hyp_N$1_H$2.log | awk '{print $2}')
  echo "### N=$1 H=$2 $(grep -h RESULT hyp_N$1_H$2.log | cut -c1-40) dump=$d"
  [ -z "$d" ] && continue
  python3 $P/conv397.py $d lat_N$1_H$2.json W_PC-N$1-H$2 > /dev/null || continue
  for al in NCPRh NCSNQ NCSNQe NCPE; do
    r=$(NPROC=1 timeout 1200 python3 $P/ej412.py 2 $al file lat_N$1_H$2.json variants N= 2>&1 | grep -E "#0 n=|Error|assert" | head -2 | tr '\n' ' ')
    echo "lat_N$1_H$2 ej412 $al :: $r"
  done
  r=$(timeout 1200 python3 /home/user/mordor/experiments/amalgamation/direct391/cc402.py 2 NC3 none file lat_N$1_H$2.json 2>&1 | grep -E "#0 n=|Error" | head -1)
  echo "lat_N$1_H$2 cc402 NC3 :: $r"
done
echo FACTORY2DONE
