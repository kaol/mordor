cd /home/user/mordor/experiments/amalgamation/brief431/runs
col=$1; w=$2; shift; shift
for C in "$@"; do
  nm=$(echo $C | cut -d: -f1); pre=$(echo $C | cut -d: -f2)
  SYMW=$pre timeout 7000 python3 ../probes/enc431t.py gl_U7_R5_s5.json SC+JTOP+$w+$col m_${col}_${w}_128_$nm.json > rt_${col}_${w}_128_$nm.txt 2>&1
done
echo DONE > done_${col}_${w}_128_$nm.txt
