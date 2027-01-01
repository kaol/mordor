cd /home/user/mordor/experiments/amalgamation/brief431/runs
for C in "$@"; do
  nm=$(echo $C | cut -d: -f1); pre=$(echo $C | cut -d: -f2)
  SYMW=$pre timeout 7000 python3 ../probes/enc431t.py gl_U7_R5_s5.json SC+JTOP+HU0+XE+JSU+BUN m_HOC_128_$nm.json > rt_HOC_128_$nm.txt 2>&1
  echo DONE > done_HOC_128_$nm.txt
done
