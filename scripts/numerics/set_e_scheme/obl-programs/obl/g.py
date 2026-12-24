from exact import *
L,e,N=fam('g',(1,1,1,2,3,2,2,0,0)); print('f3g: terms of N',len(N),'lines',L[:7])
D=chain([0,1],[(2,x,{0:-x,1:-x},u)]); LD=D(ld(L,e,UN(3,4,6))); n=D(N); n1=du(n); assert max(wt(n,(0,)*10+(1,0)))==1
print('double soft letter D: photons 0,1, electrons 3,4,6'); c=letter('1',n,LD,3); cA=letter('A (row coefficient)',part(n,(0,)*10+(1,0),1),LD,3); print('    c =',c)
Dl=two(['x','3','y','4','','4','x','5','y'],'p',(0,1),(1,1,2,3,2)); G=two(['x','3','y','4','x','5','y'],'p',(0,1),(1,1,2,3,2))
# row: k3 = x (p - k1 - k2) + xi, with the outer two loops free: means a,b, covariances A,M,B are exact variables here
row('row of A',n1,D(Dl),D(G)); say('soft weights of Delta, G (critical 3)',(min(wt(D(Dl),SW)),min(wt(D(G),SW))))
hardF('electron-integrated c against F',c)
print('one soft photon: order = lowest weight, no letter if >= 1')
for s,o in ((0,1),(1,0)):
    K=chain([s],[(o,q,{s:-y},w),(2,x,{0:-x,1:-x},u)]); k=K(N); T,m=top(k,(w,u)); say(f'photon {s}: N, and the two-loop block of the photons {o},2',(wt(k,SW)[0],wt(T,SW)[0],f'top degree {m}'))
    t2=part(T,(0,)*10+(1,0),1); say(f'   nested A',wt(t2,SW)[0])
