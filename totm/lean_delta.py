# onShell delta_2, delta_m evaluated from the Lean definitions (selfEnergyLoopA/B), against Sigma of my engine; units m=1, divided by x
import mpmath as mp
mp.mp.dps=25
l,L=mp.mpf(11)/13,mp.mpf(40)/13
D=lambda M,s,x: x+(1-x)*M**2+x*(1-x)*s
A=lambda s: -2*mp.quad(lambda x:(1-x)*mp.log(D(L,s,x)/D(l,s,x)),[0,1])   # -(e^2/8pi^2)=-2x
B=lambda s: -4*mp.quad(lambda x: mp.log(D(L,s,x)/D(l,s,x)),[0,1])
dA,dB=mp.diff(A,-1),mp.diff(B,-1)
print('delta2/x',A(-1)-2*dA+2*dB,' deltam/x',B(-1)-2*dA+2*dB)
