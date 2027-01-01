cd /home/user/mordor/experiments/amalgamation/direct429
k=$1
awk -v k=$k 'NR % 4 == k' nd_list.txt | while read L; do
  b=$(basename $L .json)
  for F in HU1 HU1,TIGHT; do
    r=$(timeout 1200 python3 enc429.py $L $F NONE nd_models/m_${F}_$b.json 2>&1 | grep "RESULT\|REPLAY\|Error\|Trace" | sed 's/ S=.*bf429=/ bf429=/' | tr '\n' ' ')
    echo "$b $F :: $r" >> batch_$k.txt
  done
done
echo DONE >> batch_$k.txt
