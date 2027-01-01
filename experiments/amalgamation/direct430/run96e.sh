cd /home/user/mordor/experiments/amalgamation/direct430
timeout 5000 python3 enc430t.py gl_U7_R8_s8.json SC+JTOP+HU0+XE+UFN t_UF_HE_96.json > rt_UF_HE_96.txt 2>&1 &
timeout 5000 python3 bk430.py gl_U7_R8_s8.json UFX HU0+XE b_UF_HE_96.json > rb_UF_HE_96.txt 2>&1 &
timeout 5000 python3 enc430t.py gl_U7_R8_s8.json SC+JTOP+XE+UFN t_UF_XE_96.json > rt_UF_XE_96.txt 2>&1 &
timeout 5000 python3 enc430t.py gl_U7_R5_s5.json SC+JTOP+HU0+UFN t_UF_HU0_128b.json > rt_UF_HU0_128b.txt 2>&1 &
wait
