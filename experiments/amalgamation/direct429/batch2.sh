cd /home/user/mordor/experiments/amalgamation/direct429
list=$1; k=$2; P=$3
awk -v k=$k -v P=$P 'NR % P == k' $list | while read L; do
  b=$(basename $L .json)
  for F in HU1 HU1,TIGHT; do
    r=$(timeout 3000 python3 enc429.py $L $F NONE nd_models/m_${F}_$b.json 2>&1 | grep "RESULT\|REPLAY\|Error\|Trace" | sed 's/ S=.*bf429=/ bf429=/' | tr '\n' ' ')
    echo "$b $F :: $r" >> b2_$(basename $list .txt)_$k.txt
  done
done
echo DONE >> b2_$(basename $list .txt)_$k.txt
