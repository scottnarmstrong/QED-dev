"""Numerical check (60 digits) of the block formulas, of s,c in each chart basis, of the gates and of the size bounds."""
import random,mpmath as mp
mp.mp.dps=60;random.seed(5);F=mp.mpf;worst=0;mg=99;dich=0
for it in range(4000):
    al=[F(10)**random.uniform(-6,3) for _ in range(8)];a0,a1,a2,a3,a4,a5,a6,a7=al
    M=mp.matrix([[a0+a3+a4+a5,a4+a5,a5],[a4+a5,a1+a4+a5+a6,a5+a6],[a5,a5+a6,a2+a5+a6+a7]]);vv=mp.matrix([a3+a4+a5,a4+a5+a6,a5+a6+a7])
    I=M**-1;s=I*vv;V=a1+a4+a5+a6;x1,x4,x5,x6=a1/V,a4/V,a5/V,a6/V;q=x5+x6;r=x4+x5;X=x4+x5+x6
    c2=a2+V*x4*q;c7=a7+V*x1*q;W=c2+c7;y=c7/W;g=V*(x4*x6-x1*x5)/W
    w0,w1,w2,w3=a2+V*x4*x5,a7+V*x1*x6,V*x1*x5,V*x4*x6
    al_=V*x5*x6+(w0*w3+w1*w2+2*w2*w3)/W-w2*w3*0;be=V*x1*x4+(w0*w2+w1*w3+0*w2)/W
    # exact alpha,beta
    al2=V*(x5*x6+x4*x6*(1-y)+x1*x5*y)-V*V*(x4*x6-x1*x5)**2/W;be2=V*(x1*x4+x1*x5*(1-y)+x4*x6*y)
    b0=a0+al2;b3=a3+be2;T=b0+b3;z=b3/T
    U=mp.det(M);Phi=a3+a4+a5+a6+a7-(vv.T*I*vv)[0]
    e=[U/(V*W*T)-1,  (V*X*X+W*y*y+T*z*z)/((vv.T*I*vv)[0])-1, z/s[0]-1,(y+g*z)/s[2]-1,(X-r*s[0]-q*s[2])/s[1]-1,
       (1/T)/I[0,0]-1,(1/W+g*g/T)/I[2,2]-1,(g/T)/I[0,2]-1 if g else 0]
    worst=max([worst]+[abs(t) for t in e])
    ga=[W/(V*x4*x5),W*(1-y)/(V*x4*x6),W*y/(V*x1*x6),W*y/(V*x1*x5),T*z/(V*x1*x4),T*(1-z)/(V*x5*x6),T*(1-z)*W/(w0*w3),T*(1-z)*W/(w1*w2),T*z*W/(w0*w2),T*z*W/(w1*w3)]
    mg=min([mg]+ga)
    B=a2+a7
    if B<W/2 and max(x1*x5,x1*x6,x4*x5,x4*x6)*V*8<W:dich+=1
print('formula error',mp.nstr(worst,3),'smallest gate ratio',mp.nstr(mg,6),'dichotomy failures',dich)
