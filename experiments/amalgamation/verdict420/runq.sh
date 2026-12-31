cd /home/user/mordor/experiments/amalgamation/verdict420
python3 enc420.py gl_U8_R3_s2.json HU1+SC+CGF m_HU1+SC+CGF_U8R3.json > r_HU1+SC+CGF_U8R3.txt 2>&1
python3 bk420.py gl_U8_R3_s2.json CGS HU1 bk_CGS_U8R3.json > rbk_CGS_U8R3.txt 2>&1
python3 bk420.py gl_U8_R5_s6.json CGS HU1 bk_CGS_U8R5.json > rbk_CGS_U8R5.txt 2>&1
