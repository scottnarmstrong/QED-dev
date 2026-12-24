from dr2 import *
X=lambda n:piece(n)
nP=rat(1/(8*(d-1)*(d-2))); 
pr=lambda n:X(n)*nP; tr=lambda n:X(n)*mpf('0.125')
one=S(0,[1]); m1=X('F1aS0')*mpf(.5)
F2_1,F1_1=pr('F1aV0p'),tr('F1aV0t'); F2_1m,F1_1m=pr('F1aV1p')*-1,tr('F1aV1t')*-1; F2_1mm,F1_1mm=pr('F1aV2p'),tr('F1aV2t')
F2_2,F1_2=pr('F2aV0p')+pr('F2bV0p'),tr('F2aV0t')+tr('F2bV0t'); F2_2m,F1_2m=(pr('F2aV1p')+pr('F2bV1p'))*-1,(tr('F2aV1t')+tr('F2bV1t'))*-1
m2=(X('F2aS0')+X('F2bS0'))*mpf(.5)-m1*X('F1aS1')*mpf(.5)
print('m1',m1.show(3));print('m2',m2.show(3))
a2=F2_2+m1*F2_1m-F1_1*F2_1; print('F2_2 bare',F2_2.show(3)); print('mass ct',(m1*F2_1m).show(3)); print('-F1F2',(F1_1*F2_1*-1).show(3)); print('a2/16',(a2*(mpf(1)/16)).show(3)); print('target',mp.nstr(mpf(197)/144+pi**2/12-pi**2/2*log(2)+3*zeta(3)/4-(mpf(119)/36-pi**2/3),16))
F2h2=a2+F1_1*F2_1; F1h2=F1_2+m1*F1_1m; print('F1hat2',F1h2.show(3)); print('F1hat1',F1_1.show(3))
F2h1m=F2_1m  # d/d(insertion)
ct=m1*F2_2m+m1*m1*F2_1mm+m2*F2_1m-F1_1*F2h2-F1h2*F2_1+F1_1*F1_1*F2_1-0*F2_1
print('a3 counterterm part /64 (coefficient of (alpha/pi)^3):',(ct*(mpf(1)/64)).show(3),' (poles only are meaningful)')
print(' mass part',((m1*F2_2m+m1*m1*F2_1mm+m2*F2_1m)*(mpf(1)/64)).show(3)); print(' charge part',((F1_1*F1_1*F2_1-F1_1*F2h2-F1h2*F2_1)*(mpf(1)/64)).show(3))
for y in 'ab': print('bare F2 of f2'+y,(pr(f'F2{y}V0p')*(mpf(1)/16)).show(3),'| mass-ct',((m1*pr(f'F2{y}V1p'))*(mpf(-1)/64)).show(3))
