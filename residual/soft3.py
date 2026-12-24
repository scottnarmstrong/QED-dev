import sympy as sp
J3,J2,j1,j2,s,sp_,S2,S2p,F,c1=sp.symbols("J3 J2 j1 j2 s s' S2 S2' F c1")
F22=J2+sp_*F; F11=s+j1; F23=J3+sp_*F22+(S2p-sp_**2)*F; F12=j2+s*F11+(S2-s**2)
a2=F22-F11*F; a3=F23-F11*a2-F12*F
rhs=J3-j1*J2+(j1**2-j2)*F+c1*(J2-j1*F)+F*(S2p-S2-s*c1)
print('a2 = J2 - j1 F + c1 F:',sp.expand(a2.subs(sp_,s+c1)-(J2-j1*F+c1*F))==0,'; a3 identity:',sp.expand(a3.subs(sp_,s+c1)-rhs)==0)
