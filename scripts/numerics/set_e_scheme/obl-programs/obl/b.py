from exact import *
L,e,N=fam('b',(1,1,1,2,2,3,2,0,0)); print('f3b: terms of N',len(N),'lines',L[:7])
Dl=two(['x','3','y','4','x','5','','5','y'],'p',(0,1),(1,1,2,2,3)); G=two(['x','3','y','4','x','5','y'],'p',(0,1),(1,1,2,2,3))
D=chain([0,1],[(2,x,{1:-x},u)]); n=D(N); U1=lambda P:part(P,(0,)*10+(1,0),1); row('row of A',du(n),D(Dl),D(G)); LD=D(ld(L,e,UN(3,4,5)))
print('double soft letter D: photons 0,1, electrons 3,4,5'); c=letter('1',n,LD,3); letter('A (row coefficient)',U1(n),LD,3); say('soft weights of Delta, G (critical 3)',(min(wt(D(Dl),SW)),min(wt(D(G),SW)))); print('    c =',c)
hardF('electron-integrated c against F',c)
K=chain([1],[(0,q,{1:-y},w),(2,x,{1:-x},u)]); k=K(N); LE=K(ld(L,e,UN(5))); print('one soft letter E: photon 1, electron 5')
BB_,m=top(k,(w,)); letter('1',k,LE,1); letter('A (row coefficient)',U1(k),LE,1); letter(f'B, degree {m}',BB_,LE,1); letter('BA',U1(BB_),LE,1); letter('Delta',K(Dl),LE,1)
# B along D: the part of top degree in the covariance p of k1 at fixed k2
Z=chain([1],[(0,q,{1:-y},w),(2,x,{1:-x},u)])(N); Bt,_=top(Z,(w,)); WB=(1,1,2,2,2,1,1,0,0,2,0,0); say('omitted BD: soft weight along D of the B part, and of its row (critical 3)',(min(wt(Bt,WB)),min(wt(U1(Bt),WB))))
print('photon 0 outside the block P = {1,2,...}: order of the P part'); K0=chain([0],[(1,q,{0:-y},w),(2,x,{1:-x},u)]); T,m=top(K0(N),(w,u)); say(f'P, degree {m}; nested A',(wt(T,SW)[0],wt(U1(T),SW)[0] if U1(T)!=0 else None))
E53=ld(L,e,UN(3,4,5)); Z=K(E53); say('T_E T_D: lead_E(E[D3 D4 D5]) = lead_E(E[D5]) * E[D3 D4] at k1 = 0',part(Z,SW,1)==part(LE,SW,1)*K(ld(L,e,UN(3,4))).compose(O,O,O,O,O,q,y,x,r,w,u,d,ctx=B))
