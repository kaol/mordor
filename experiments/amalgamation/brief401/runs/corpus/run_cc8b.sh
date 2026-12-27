#!/bin/bash
# usage: run_cc8b.sh COLS WORLD files...   (one line per lattice; exact over all F per lattice)
export PYTHONPATH=/home/user/mordor/experiments/amalgamation:/home/user/mordor/experiments/separation
C=$1; W=$2; shift 2
for f in "$@"; do
  echo "$(basename $f) :: $(timeout 1500 python3 /home/user/mordor/experiments/amalgamation/brief401/probes/cc8b.py 2 $C $W file $f 2>&1 | grep '#0\|Error\|assert' | sed 's/(rows=[^)]*)//g' | tr '\n' ' ')"
done
echo DONE
