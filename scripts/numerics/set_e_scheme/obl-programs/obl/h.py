"""O2, O4 for f3h (word 0 1 1 2 2 0, line powers (1,1,1;4,2,2)): the D letter and K1 for the terms D, BD, AD, ABD, exactly in d.  E, AE, BE, ABE follow by 1 <-> 2."""
from exact import *
L,e,N=fam('h',(1,1,1,4,2,2,0,0,0)); print('f3h: terms of N',len(N),'lines',L[:6])
pi=[0,2,1,3,5,4,8,7,6,9]; say('N symmetric under photons 1 <-> 2',C.from_dict({tuple(int(ee[pi[k]]) for k in range(10)):v for ee,v in N.to_dict().items()})==N)
U1=lambda P:part(P,(0,)*10+(1,0),1); W1=lambda P:part(P,(0,)*9+(1,0,0),1)
# D: photons 0,1 soft, electrons 3 (power 4), 4 (power 2). Hard block B = {photon 2, electron 5}: k3 = x(p-k1) + xi, u = 1/(2V), x = a5/V
D=chain([0,1],[(2,x,{0:-x},u)]); n=D(N); LD=D(ld(L,e,UN(3,4))); assert max(wt(n,(0,)*10+(1,0)))==1
print('double soft letter D: label E[D3 D4], that is powers (3,1) = [3,0,1]')
cD=letter('D',n,LD,2); print('    c =',cD); hardF('electron-integrated c against F',cD)
# T_B N = H Ins e^(-V x^2) + 2u ([N]_u/2 - f Ins) e^(-a2),  H = 2u f + rho
f_=2+(d**2-4)*x*Q(1,2); rho=x*(2-x)*(2+(d-2)*x); H=2*u*f_+rho; cG=lambda G:(d-2)**2*G        # c = (d-2)^2/(4(d-1))
wB,gB=['x','3','y','4','y','3','','3','x'],['x','3','y','4','y','3','x']; nB=(1,1,4,2,0)
IB,GB=D(two(wB,'p',(0,1),nB)),D(two(gB,'p',(0,1),nB)); row('row of B',du(n),IB,GB); IB=-IB
print('BD'); say('  lowest soft weight of the insertion Ins_B (critical 2)',wt(IB,SW)[0])
cBo=letter('BD, on-shell part H Ins_B',H*IB,LD,2); cBs=letter('BD, sharp part 2u([N]_u/2 - f Ins_B)',U1(n)-2*u*f_*IB,LD,2); print('    c sharp =',cBs)
# AD, ABD: block A = {photon 1, electron 4} is soft. Only its on-shell row H1 Ins_A enters; H1 = 2w f(y) + rho(y) has lowest weight 1, 4y = 2 E[D4] at k1 = 0; label E[D3] E[D4]|_{k1=0} = [3,1,0]
f1=f_.compose(O,O,O,O,O,O,O,y,O,O,O,d,ctx=B); r1=rho.compose(O,O,O,O,O,O,O,y,O,O,O,d,ctx=B); H1=2*w*f1+r1; WD=(1,0,2,0,0,0,1,0,0,2,0,0)
say('row of A: leading part of H1 along D is 4y',(min(wt(H1,WD)),part(H1,WD,1)==4*y))
K=chain([0],[(2,x,{0:-x},u)]); IA=K(two(['x','3','','3','y','4','y','3','x'],'p',(0,2),nB)); GA=K(two(gB,'p',(0,2),nB)); IA=-IA
Z=chain([0],[(1,y,{0:-y},w),(2,x,{0:-x},u)])(N); W0=du(Z.compose(a,b,AA,MM,BB,q,x,y,r,u,w,d,ctx=B)); ex=lambda P:P.compose(a,b,AA,MM,BB,q,x,y,r,u,w,d,ctx=B)
row('row of A',W0,-ex(IA),ex(GA))
def one(w_):
    """one-loop F2 trace, photon 0, electron line of power 4"""
    num2l.CH['tmp1']=(w_,1); T={}
    for nn,v in num2l.numer('tmp1','p').items():
        for m,cc in v.to_dict().items(): t=(nn[0]-int(m[1]),nn[2]-int(m[3])); l=T.setdefault(t,[Q(0)]*16); l[int(m[0])]+=cc
    return chain([0],[])(mean([[1,0,0],[1,0,0]],[0,1],(1,4),[(t,cc) for t,cc in T.items() if any(cc)],sign=False))
IAB,G1=one(['x','3','','3','','3','x']),one(['x','3','','3','x']); row('row of B in Ins_A (Ins_A = -Delta_A, so G enters with the other sign)',du(IA),IAB,G1)
print('AD, ABD: H1 (soft, 4y) times the insertion; label [3,1,0] = E[D3] E[D4]|_{k1=0}, critical weight of the insertion 1')
L3=K(ld(L,e,UN(3))); cA=letter('Ins_A (AD)',IA,L3,1)
cABo=letter('H Ins_AB (ABD, on-shell part)',H*IAB,L3,1); cABs=letter('2u([Ins_A]_u/2 - f Ins_AB) (ABD, sharp part)',U1(IA)-2*u*f_*IAB,L3,1)
say('group, on-shell part: 2(c[Ins_A] - c[H Ins_AB]) = c_D',2*(cA-cABo)==cD-cBo); say('group, sharp part: 2 c[ABD sharp] = c[BD sharp]',2*cABs==cBs)
say('   control: AD alone has 2 c[Ins_A] = c_D',2*cA==cD)
print('    c[Ins_A] =',cA); print('    c[H Ins_AB] =',cABo)
