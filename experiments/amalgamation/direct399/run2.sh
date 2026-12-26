export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
for f in $@; do
  echo "$(basename $f) :: $(timeout 1500 python3 /home/user/mordor/experiments/amalgamation/direct399/cc422.py 2 SF,SFe,FD,QE,SFn,FDn,QEn none file $f 2>&1 | grep '#0\|Error\|assert' | sed 's/(rows=[^)]*)//g' | tr '\n' ' ')"
done
