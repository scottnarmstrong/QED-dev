from exact import *
L,e,N=fam('j',(1,1,1,3,3,2,0,0,0)); print('f3j: terms of N',len(N),'lines',L[:6])
Dl=two(['x','3','y','4','','4','y','3','x'],'p',(0,1),(1,1,3,3,0)); G=two(['x','3','y','4','y','3','x'],'p',(0,1),(1,1,3,3,0))
D=chain([0,1],[(2,x,{0:-x,1:-x},u)]); n=D(N); assert max(wt(n,(0,)*10+(1,0)))==1; row('row of A',du(n),D(Dl),D(G))
LD=D(ld(L,e,UN(3,4))); print('double soft letter D: photons 0,1, electrons 3,4'); c=letter('1',n,LD,2); cA=letter('A (row coefficient)',part(n,(0,)*10+(1,0),1),LD,2); say('soft weights of Delta, G (critical 2)',(min(wt(D(Dl),SW)),min(wt(D(G),SW)))); print('    c =',c)
hardF('electron-integrated c against F',c)
K=chain([0],[(1,y,{0:-y},w),(2,x,{0:-x,1:-x},u)]); k=K(N); LC=K(ld(L,e,UN(3))); print('one soft letter C: photon 0, electron 3')
U1=lambda P:part(P,(0,)*10+(1,0),1); P_,m=top(k,(w,u)); say('top degree of P',m)
cc=letter('1',k,LC,1); letter('A (row coefficient)',U1(k),LC,1); letter('P',P_,LC,1); letter('PA',U1(P_),LC,1); kd=K(Dl); letter('Delta',kd,LC,1); Pd,md=top(kd,(w,)); letter(f'P(Delta), degree {md}',Pd,LC,1)
F2=K(two(['x','3','y','4','y','3','x'],'p',(1,2),(1,1,3,2,0))); F2=F2.compose(O,O,O,O,O,q,y,x,r,w,u,d,ctx=B); say('c of C = k * F2 numerator of f2b on the hard photons, k',[v for v in (1,-1,2,-2,4,-4,8,-8) if cc==v*F2])
T=c*D(ld(L,e,UN(3,4))); T=T   # T_D N
K2=chain([0],[(1,y,{0:-y},w),(2,x,{0:-x,1:-x},u)]); E34=K2(ld(L,e,UN(3,4))); E3=K2(ld(L,e,UN(3))); E4=K2(ld(L,e,UN(4))).compose(O,O,O,O,O,q,y,x,r,w,u,d,ctx=B); say('T_C T_D: lead_C(E[D3 D4]) = lead_C(E[D3]) * E[D4] at k0 = 0',part(E34,SW,1)==part(E3,SW,1)*E4)
# omitted forests PD, PAD: soft weight along D of the P part (top degree in w, u) and of its row; along D the variables of photon 1 are soft too: b, y weight 1, w, B weight 2
WP=(1,1,2,2,2,0,1,0,0,2,0,0); say('omitted PD, PAD: soft weight along D of the part of top degree in the block P, and of its row (critical 2)',(min(wt(P_,WP)),min(wt(U1(P_),WP))))
