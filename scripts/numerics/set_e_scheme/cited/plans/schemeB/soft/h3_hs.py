"""K1 for f3h in the laptop's outer-loop representation (hs.py): the D-leading part of the UV-subtracted object is G x (leading part of the
label (3,1) lift) with nothing left over, and the insertion part likewise; then the extra pair of the order A-after-D cancels: DA = T_C(DA)."""
import sys; sys.path.insert(0,'.'); d=sys.argv[1]; sys.argv=['hs.py',d,'2','all']
from hs import *
print('d',DD,' D-lead not of label form, terms per mode:',{m:len(p) for m,p in rest.items()},' insertion part not of label form:',{m:len(p) for m,p in restI.items()})
print('   G nonzero modes',[m for m,g in GG.items() if g],' H nonzero modes',[m for m,g in HH.items() if g])
rd={m:red(p) for m,p in DA.items()}; print('   T_A(D) - T_C T_A(D) =',oadd((rd,1),(TC(DA),-1)),'   control T_D - T_C T_D nonzero modes:',list(oadd(({m:red(p) for m,p in Dl.items()},1),(TC(Dl),-1))))
