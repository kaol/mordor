#!/bin/bash
P=../../probes/abs397.py
for n in 20 21 22 23 24 26; do
 for spec in "hyp land,min1,Jne,u,mono1,rht_car1,rht_car2" "hyp land,min1,Jne,u,mono1,rht_car1,rht_car2,rht_car3" "hyp land,min1,u,mono1,rht_car1,rht_car2,rht_car3,rht_head1,rht_head2,rht_head3" "hyp land,min1,Jne,u,mono1,rht_car1"; do
  set -- $spec
  echo "### N=$n mode=$1 groups=$2"
  timeout 1200 python3 $P $n 7 $1 $2 2>&1 | grep -E "RESULT|dumped"
 done
done
echo BATCH2DONE
