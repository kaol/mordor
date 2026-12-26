#!/bin/bash
P=../../probes/abs397.py
B=land,min1,Jne,u,mono1
for n in 19 20 21 22 23 24; do
 for spec in "hgq rht_car1,rht_car2" "hgq rht_car1,rht_car2,rht_car3" "hyp rht_car1,rht_car2,rht_car3,rht_head1,rht_head2,rht_head3" "hyp rht_car1,rht_car2,rht_car3,rht_head1" "qj rht_car1" "qj rht_car1,rht_car2,rht_car3"; do
  set -- $spec
  echo "### N=$n mode=$1 extra=$2"
  timeout 900 python3 $P $n 7 $1 $B,$2 core 2>&1 | grep -E "RESULT|MINCORE|dumped"
 done
done
echo BATCH1DONE
