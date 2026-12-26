export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
for f in $@; do
  r=$(timeout 3000 python3 ../cc414.py 2 SNQ,SNQe none file $f 2>&1 | grep -E "#0 n=|Error|assert" | head -2 | tr '\n' ' ')
  echo "$f :: $r"
done
