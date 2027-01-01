"""brief428 independent brute force (uses only lib428, written from the statements; no code shared with the encoders
or with vrf4xx).  Usage: python3 vrf428.py MODEL.json [...]   Model: {sets, F, k, S, sigma?}.
Prints, for the model's simple cycle: HU_1, N, h(J_C), H, T*, and the columns
  JSA  some flat z: T* <= F(a z, T*)            JSAR  the same with z <= a(z)        JSR  some y in R_2
  JSF  some flat y (mutant)                     JSW/JSWR every maximal (rising) flat z (mutants)
  JDA  some flat z: F(m_i,T*) <= F(a z,T*) all i (jointAtom_gfp hypothesis)
  JUN/JUNR  T* <= join_{flat (rising) z} F(a z,T*)      AU/AUA every edge atom <= a(z), z flat
  AUR  every edge atom <= some rising flat z    AUM  every edge atom m <= a(m) (mutant)
  DIRU the family F(a z,T*) (z flat) has a greatest member    DIRT the same truncated at T*
  HDX, CGS, PHI (join_i F(m_i,T*) = T*), Jtop, Ttop."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief428/probes')
from lib428 import Mod, Cycle, load, cycle_seq
for p in sys.argv[1:]:
    m = load(p); M = Mod(m); seq = cycle_seq(m, M); C = Cycle(M, seq); r = C.cols(); L = M.L
    print(p.split('/')[-1], 'HU1', M.HU1, 'R3tight', M.tight3, 'N', C.N, 'cycle', seq, 'atoms', [m['sets'][x] for x in C.m],
          'J', m['sets'][C.Jc], 'h(J)', L.h[C.Jc], 'H', L.h[L.top], 'T*', m['sets'][r.pop('Tstar')])
    print('   ', r)
