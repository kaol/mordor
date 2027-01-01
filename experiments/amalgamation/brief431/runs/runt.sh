cd /home/user/mordor/experiments/amalgamation/brief431/runs
for C in "$@"; do
  nm=$(echo $C | cut -d: -f1); pre=$(echo $C | cut -d: -f2)
  if [ $nm = 96 ]; then timeout 5000 python3 ../probes/enc431t.py gl_U7_R8_s8.json SC+JTOP+HU0+XE+XDA+JSU m_TCD_96.json > rt_TCD_96.txt 2>&1
  else SYMW=$pre timeout 7000 python3 ../probes/enc431t.py gl_U7_R5_s5.json SC+JTOP+HU0+XE+XDA+JSU m_TCD_128_$nm.json > rt_TCD_128_$nm.txt 2>&1; fi
  echo DONE > done_TCD_$nm.txt
done
