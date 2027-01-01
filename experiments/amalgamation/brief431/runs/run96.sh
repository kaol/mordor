cd /home/user/mordor/experiments/amalgamation/brief431/runs
timeout 5000 python3 ../probes/enc431t.py gl_U7_R8_s8.json SC+JTOP+HU0+XE+U2N m_U2N_HU0XE_96.json > rt_U2N_HU0XE_96.txt 2>&1
timeout 3000 python3 ../probes/enc431t.py gl_U7_R8_s8.json SC+JTOP+HU0+XE+AUN m_AUN_HU0XE_96.json > rt_AUN_HU0XE_96.txt 2>&1
timeout 3000 python3 ../probes/enc431t.py gl_U7_R8_s8.json SC+JTOP+HU0+XE+BUN m_BUN_HU0XE_96.json > rt_BUN_HU0XE_96.txt 2>&1
echo DONE96 > done96.txt
