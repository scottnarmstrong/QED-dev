"""sharp two-loop P terms: h=ord U on all polar rays (v_a0,v_a1>=0)."""
from fan2 import *
for g,U_,ix in(('2a',U,[0,1,2,3,4]),('2b',z5(U),[0,1,2,3])):
    R_,_=rays(U_,Fn,ix,True); r=sorted((v,min(sum(a*b for a,b in zip(m,v)) for m in exps_(U_,ix))) for v in R_ if v[0]>=0 and v[1]>=0); print(g,'polar',len(r),'max|h|',max(abs(h) for v,h in r),r)
