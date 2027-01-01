cd /home/user/mordor/experiments/amalgamation/direct430
timeout 5000 python3 enc430t.py gl_U7_R8_s8.json SC+JTOP+HU0+XT+UFN t_UF_HX_96.json > rt_UF_HX_96.txt 2>&1 &
timeout 5000 python3 bk430.py gl_U7_R8_s8.json UFX HU0+XT b_UF_HX_96.json > rb_UF_HX_96.txt 2>&1 &
timeout 5000 python3 enc430t.py gl_U7_R8_s8.json SC+JTOP+HU0+UFN t_UF_HU0_96.json > rt_UF_HU0_96.txt 2>&1 &
timeout 5000 python3 enc430t.py gl_U7_R8_s8.json SC+JTOP+XT+UFN t_UF_XT_96.json > rt_UF_XT_96.txt 2>&1 &
wait
