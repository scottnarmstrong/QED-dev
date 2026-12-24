# f3j / f2b: same as cibp.py with the f2b family (k1^2, k2^2, (k1-P)^2-1, (k1+k2-P)^2-1, (k1+k2)^2) in my IBP
import sys; sys.argv=[sys.argv[0]]
sys.path.insert(0,'../drsplit')
import ctsym as C
from fractions import Fraction as Fr
H=Fr(1,2)
C.FAM=[((1,0),0),((0,1),0),((-1,0),1),((-1,-1),1),((1,1),0)]
C.SP={('P',0):{0:H,2:-H},('P',1):{4:H,3:-H,0:-H,2:H},(0,0):{0:Fr(1)},(1,1):{1:Fr(1)},(0,1):{4:H,0:-H,1:-H}}
for _ in range(20): C.chk()
C.ZS,C.NZ=C.zero_sectors(); print('nonzero sectors',C.NZ)
src=open('cibp.py').read()
src=src.split("import sympy as sp\n",1)[1].replace('lp_i.pkl','lp_j.pkl').replace('perm=[0,1,2,4,3]','perm=[0,1,2,3,4]')
exec("import sympy as sp, pickle, time\n"+src)
