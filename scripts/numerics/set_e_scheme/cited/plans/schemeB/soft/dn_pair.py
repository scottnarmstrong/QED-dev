"""Run inside a copy of the laptop's folder sharp/: in f3h the forests {D,A} and {D,C,A} (UV factor e^{-a} of a soft photon) cancel: DA - T_C DA = 0. usage: dn_pair.py d"""
import sys; sys.path.insert(0,'.'); sys.argv=['x',sys.argv[1],'2','all']
from hs import *
rd={m:red(p) for m,p in DA.items()}; print('d',DD,'modes of T_A D',{m:len(p) for m,p in rd.items()},' D,A minus D,C,A =',oadd((rd,1),(TC(DA),-1)))
print('   control, same for D without A:',{m:len(p) for m,p in oadd(({m:red(p) for m,p in Dl.items()},1),(TC(Dl),-1)).items()})
