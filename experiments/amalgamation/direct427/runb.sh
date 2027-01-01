cd /home/user/mordor/experiments/amalgamation/direct427
export PYTHONPATH=..:/home/user/mordor/experiments/separation
for spec in "$@"; do nm=${spec%%:*}; v=${spec#*:}; SYMV=$v python3 bk427.py gl_U7_R5_s5.json HJDX HU1 b_HJDX_U7R5_$nm.json > rb_HJDX_U7R5_$nm.txt 2>&1; done
