from eng import *
import sys
ex=-31+20/3*math.pi**2-8*math.pi**2*math.log(2)+12*1.2020569031595942
print('target',ex)
for l in (.2,.1,.05,.025,.0125):
    L=20/l; r=[]
    for n in (28,40):
        R=smooth(n,3); R1=smooth(120,4)
        F22=val('F2','a',l,L,rule=R)+val('F2','b',l,L,rule=smooth(2*n,3)); F21=val('F2',1,l,L,rule=R1); dF=val('F2',1,l,L,('1',),rule=R1); F11=val('F1',1,l,L,rule=R1); S=val('S',1,l,L,rule=R1)
        r.append(F22-S*dF-F11*F21)
    print('lam %.4f Lam %.0f a2='%(l,L),r,'(a2-target)/lam',(r[-1]-ex)/l,' without Z:',F22-S*dF,flush=True)
