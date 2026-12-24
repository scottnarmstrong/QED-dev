import sys; sys.path.insert(0,'eng')
from eng import *
for l,L,ns in ((11/13,40/13,(24,36)),(.4,6.,(28,40)),(.1,100.,(40,52))):
    for n in ns:
        R=smooth(n,3); R1=smooth(120,4)
        F22=val('F2','a',l,L,rule=R)+val('F2','b',l,L,rule=smooth(2*n,3)); F21=val('F2',1,l,L,rule=R1); dF=val('F2',1,l,L,('1',),rule=R1); F11=val('F1',1,l,L,rule=R1); S=val('S',1,l,L,rule=R1)
        print(l,L,n,'a2 =',F22-S*dF-F11*F21,flush=True)
