cd /home/user/mordor/experiments/amalgamation/direct426
for spec in "$@"; do nm=${spec%%:*}; v=${spec#*:}; SYMW=$v python3 enc426.py gl_U7_R5_s5.json HU1+SC+HDX m_HDX_U7R5_$nm.json > r_HDX_U7R5_$nm.txt 2>&1; done
