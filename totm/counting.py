"""symbolic check of (ii) and of the x^3 expansion of TOT-M; polynomial algebra, exact"""
from sympy import *
x=symbols('x')
p1,p1h,p1p,p1ph,p2,p2p=symbols('pi1 pi1_h pi1p pi1p_h pi2 pi2p')      # pi_n(-1), d_h, slope, d_h slope
f1,f1h,f12=symbols('F11 F11_h F12'); g1,gh,ghh,g2,g2h,g3=symbols('F21 F21_h F21_hh F22 F22_h F23')
z1,z2,h1,h2=symbols('z1 z2 h1 h2'); S=lambda e,n:expand(series(expand(e),x,0,n).removeO())
d=x*z1+x**2*z2; h=x*h1+x**2*h2
pole=S(h-(x*(p1+h*p1h)+x**2*p2),3); slope=S((1+d)*(1-x*(p1p+h*p1ph)-x**2*p2p)-1,3)
s=solve([pole.coeff(x,1),pole.coeff(x,2),slope.coeff(x,1),slope.coeff(x,2)],[h1,h2,z1,z2],dict=True)[0]
# Lean side: level 0 then level 1 shares of the inner classes (X+C1+C2, R+F)
D2=p1p; MU=p1                                     # delta2, delta_m-delta2 at level 0
X,R_,Xp,Rp=symbols('X R Xp Rp')                   # crossed, rainbow at the shell, slopes
muX=X+2*D2*p1; muR=R_+(-D2*p1+MU*p1h)             # value conditions
dX=Xp+2*D2*p1p; dR=Rp+(-D2*p1p+MU*p1ph)           # slope conditions
sub={p2:X+R_,p2p:Xp+Rp}
print('level 1 delta2 share sum = z2 :',expand(dX+dR-s[z2].subs(sub).subs(s))==0)
dm=S((1+d)*(1+h)-1,3)
print('level 1 dm-d2 share sum = x^2 coeff of (1+d)(1+h)-1-d :',expand(muX+muR-(dm-d).coeff(x,2).subs(s).subs(sub))==0)
ward={p1p:-f1}                                    # delta1=delta2 at level 0
d1=-(f12+3*D2*f1-2*D2*f1+MU*f1h).subs(ward)       # sum of the six charge conditions
c=S((1+d)*(1+x*(f1+h*f1h)+x**2*f12)-1,3)
sc=solve([c.coeff(x,1),c.coeff(x,2)],[z1,z2],dict=True)[0]
print('level 1 delta1 share sum = z2 of the charge condition :',expand(d1-sc[z2].subs(h1,p1).subs(sc))==0)
a3=S((1+d)*(x*(g1+h*gh+h**2*ghh/2)+x**2*(g2+h*g2h)+x**3*g3),4).coeff(x,3)
m1=z2+0; mup=h2+z1*h1
lean=(5*z1-4*z1)*g2+h1*g2h + (3*z1**2-6*z1*z1+3*z1**2)*g1+(3*z1*h1-3*z1*h1)*gh+h1**2*ghh/2 + (3*z2-2*z2)*g1+mup*gh
print('a3-F23 = Lean total (d1=d2) :',expand(a3-g3-lean)==0, ' control without mu_level1 cross term:',expand(a3-g3-lean+z1*h1*gh)==0)
