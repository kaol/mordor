cd /home/user/mordor/experiments/amalgamation/direct426
col=$1; shift
for spec in "$@"; do nm=${spec%%:*}; v=${spec#*:}; SYMW=$v python3 enc426.py gl_U7_R5_s5.json HU1+SC+$col m_${col}_U7R5_$nm.json > r_${col}_U7R5_$nm.txt 2>&1; done
