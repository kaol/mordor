export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
D=$1; shift
for f in $@; do
  echo "$(basename $f) :: $(PCDROP=$D timeout 1500 python3 /home/user/mordor/experiments/amalgamation/direct399/cc421.py 2 QMn,QDn,HDn none file $f 2>&1 | grep '#0\|Error\|assert' | sed 's/(rows=[^)]*)//g' | tr '\n' ' ')"
done
