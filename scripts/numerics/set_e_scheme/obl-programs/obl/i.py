from exact import *
L,e,N=fam('i',(1,1,1,3,2,2,2,0,0)); print('f3i: terms of N',len(N),'lines',L[:7])
pi=[0,2,1,3,5,4,8,7,6,9]; say('N symmetric under photons 1 <-> 2',C.from_dict({tuple(int(ee[pi[k]]) for k in range(10)):v for ee,v in N.to_dict().items()})==N)
K=chain([0],[(1,y,{0:-y},w),(2,q,{0:-q,1:-r},u)]); k=K(N); LC=K(ld(L,e,UN(3))); print('one soft letter C: photon 0, electron 3 (B, PB from A, PA by the symmetry)')
P_,m=top(k,(w,u)); cc=letter('1',k,LC,1); A_,mA=top(k,(u,)); letter(f'A, degree {mA}',A_,LC,1); letter(f'P, degree {m}',P_,LC,1); PA,mm=top(P_,(u,)); letter(f'PA, degree {mm}',PA,LC,1)
F2=K(two(['x','3','y','4','x','5','y'],'p',(1,2),(1,1,2,2,2))).compose(O,O,O,O,O,q,y,x,r,w,u,d,ctx=B); say('c of C = k * F2 numerator of f2a on the hard photons, k',[v for v in (1,-1,2,-2,4,-4,8,-8) if cc==v*F2])
print('two soft photons: lowest weight against the critical one (no letter if larger)')
D=chain([0,1],[(2,x+r,{0:-x-r,1:-x},u)]); say('photons 0,1, electrons 3,4 (critical 1)',wt(D(N),SW)[0])
