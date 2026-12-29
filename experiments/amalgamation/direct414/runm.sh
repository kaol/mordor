cd /home/user/mordor/experiments/amalgamation/direct414
L=$1; T=$2
for F in HOnb HOat HOinc HOco HOna; do python3 desc414.py $L.json HU0,JNT,CLOSED,$F NAF m_desc414_NAF_${F}_$T.json > r_desc414_NAF_${F}_$T.txt 2>&1; done
