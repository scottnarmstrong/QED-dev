"""O12: letters of f2a, f2b on the charge side (F1), own traces, d symbolic."""
from exact import *
def t2(base,nu,kind='t'): return two(base,kind,(0,1),nu)
UN3=lambda *i:[int(k in i) for k in range(5)]
Lx=[[1,0,0],[0,1,0],[1,0,0],[1,1,0],[0,1,0]]; ex=[0,0,1,1,1]; L_=lambda nus:mean(Lx,ex,nus,[((0,)*5,[1])],sign=False)
A2=['x','3','y','4','x','5','y']; B2=['x','3','y','4','y','3','x']
print('f2a, powers (1,1,2,2,2)'); N=t2(A2,(1,1,2,2,2)); D=chain([0,1],[]); n=D(N); lab=lambda *l:D(L_((0,0)+tuple(2-i for i in l)))
LD=lab(2,1,1)+lab(1,2,1)+lab(1,1,2); m=wt(n,SW)[0]; le,la=part(n,SW,2),part(LD,SW,2); say(f'D: lowest soft weight {m}, critical 2; lead(N) = k * lead([2,1,1]+[1,2,1]+[1,1,2]), k',[k for k in (128,-128) if le==k*la])
say('   controls: without [1,1,2]; 129 on [1,1,2]',(le in (128*part(lab(2,1,1)+lab(1,2,1),SW,2),-128*part(lab(2,1,1)+lab(1,2,1),SW,2)),le in (128*la+part(lab(1,1,2),SW,2),-128*la-part(lab(1,1,2),SW,2))))
for s,o,nm in ((0,1,'C (photon 0, line 3)'),(1,0,'E (photon 1, line 5)')):
    K=chain([s],[(o,q,{s:-y},w)]); k=K(N); T,mm=top(k,(w,)); say(nm+': lowest soft weights of N and of its UV block part (critical 0)',(wt(k,SW)[0],wt(T,SW)[0])); c0=part(k,SW,0)
    # K3: T_C of the exact D letter = lead part at the photon s soft
    kd=K(L_((0,0,0,1,1))+L_((0,0,1,0,1))+L_((0,0,1,1,0))); say('   T_C(T_D): lowest weight, terms',(wt(kd,SW)[0],len(part(kd,SW,0))))
    BD,_=top(k,(w,)); WB=(1,1,2,2,2,1,1,0,0,2,0,0); say('   one-loop block of the other photon along D: weight (critical 2)',min(wt(BD,WB)))
print('f2b, powers (1,1,3,2): line 3 = outer, 4 = inner'); N=t2(B2,(1,1,3,2,0)); n=D(N); lab=lambda i,j:D(L_((0,0,3-i,2-j,0))); m=wt(n,SW)[0]
le=part(n,SW,1); say('D: lowest soft weight (critical 1)',m)
say('   lead(N) = 128 lead([2,2]) + 256 lead([3,1])',le==128*part(lab(2,2),SW,1)+256*part(lab(3,1),SW,1)); say('   controls: 255; without [3,1]',(le==128*part(lab(2,2),SW,1)+255*part(lab(3,1),SW,1),le==128*part(lab(2,2),SW,1)))
