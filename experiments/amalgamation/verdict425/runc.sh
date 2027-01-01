cd /home/user/mordor/experiments/amalgamation/verdict425
for spec in "$@"; do nm=${spec%%:*}; v=${spec#*:}; SYMW=$v python3 enc425w.py gl_U7_R5_s5.json HU1+SC+HDA m_HDA_U7R5_$nm.json > r_HDA_U7R5_$nm.txt 2>&1; done
