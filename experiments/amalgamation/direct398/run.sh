export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
for f in $@; do
  r=$(timeout 3000 python3 /home/user/mordor/experiments/amalgamation/direct398/cc415.py 2 SH,SHe,HN,HNl none file $f 2>&1 | grep -E "#0 n=|Error|assert" | sed 's/(rows=[^)]*)//g' | head -2 | tr '\n' ' ')
  echo "$(basename $f) :: $r"
done
