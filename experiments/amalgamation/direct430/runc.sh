cd /home/user/mordor/experiments/amalgamation/direct430
enc=$1; shift
for C in "$@"; do
  nm=$(echo $C | cut -d: -f1); pre=$(echo $C | cut -d: -f2)
  if [ $enc = t ]; then SYMW=$pre timeout 7000 python3 enc430t.py gl_U7_R5_s5.json SC+JTOP+HU0+XE+UFN t_UF_HE_128b_$nm.json > rt_UF_HE_128b_$nm.txt 2>&1
  else SYMV=$pre timeout 7000 python3 bk430.py gl_U7_R5_s5.json UFX HU0+XE b_UF_HE_128b_$nm.json > rb_UF_HE_128b_$nm.txt 2>&1; fi
done
