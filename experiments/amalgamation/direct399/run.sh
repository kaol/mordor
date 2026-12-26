export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
for f in $@; do
  r=$(timeout 3000 python3 /home/user/mordor/experiments/amalgamation/direct399/cc421.py 2 QM,QMn,HD,HDn none file $f 2>&1 | grep -E "#0 n=|Error|assert" | sed 's/(rows=[^)]*)//g' | head -2 | tr '\n' ' ')
  echo "$(basename $f) :: $r"
done
