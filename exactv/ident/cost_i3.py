from cost import *; from lnum_i import *
T,S=labels(); T=T+S; D=[den(v,e) for v,e in zip(iLine,iExt)]; vs=[5,4,6,3,7,8,1,2,0]; tot=0
for j in range(6):
    CNT.clear(); R=expand([(t,[c[j]]) for t,c in T if len(c)>j and c[j]],iNuL,D,vs); s=CNT['cell']+CNT['merge']; tot+=s; print('f3i expansion, coefficient of d^%d: labels %d, terms %d, steps %d'%(j,sum(len(c)>j and c[j]!=0 for t,c in T),len(R),s))
CNT.clear(); R=expand(T,iNuL,D,vs,5); a=CNT['cell']+CNT['merge']; CNT.clear(); mean(R,[8,7,5,2,6,4,1,3,0],5); print('total',tot,'| one d, everything at once: expansion',a,'mean',CNT['cell']+CNT['merge'])
print('max degree of label coefficients',max(len(c)-1 for t,c in T))
