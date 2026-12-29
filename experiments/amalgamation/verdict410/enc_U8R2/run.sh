for spec in "HU0,HO NJOUT" "HU0,HO NLOWA" "HU0,HO NPJ" "HU0,HOtop NJOUT" "HU0,HOtop NLOWA" "HU0,HOtop NPJ"; do
  set -- $spec; echo "== $1 $2"; python3 /home/user/mordor/experiments/amalgamation/brief410/probes/enc410.py gl_U8_R2_s1.json $1 $2 m_$(echo $1 | tr ',' '_')_$2.json 2>&1 | tail -4
done
