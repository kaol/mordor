cd /home/user/mordor/experiments/amalgamation/direct429
enc=$1; shift
for C in "$@"; do
  nm=$(echo $C | cut -d: -f1); pre=$(echo $C | cut -d: -f2)
  if [ $enc = t ]; then SYMW=$pre timeout 7000 python3 enc429t.py gl_U7_R5_s5.json SC+JTOP+HU0+XT+JSU t_HX_128b_$nm.json > rt_HX_128b_$nm.txt 2>&1
  else SYMV=$pre timeout 7000 python3 bk429.py gl_U7_R5_s5.json TCX HU0+XT b_TCX_HX_128b_$nm.json > rb_HX_128b_$nm.txt 2>&1; fi
done
