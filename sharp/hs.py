"""f3h with sharp damping and true mass insertion, outer-loop representation, generic d. hs.py d CAP MODE ; objects: {(mode1,mode2): poly8}; mode K: delta in b, on-shell exponent; F: on-shell; S: exp(-a_photon)"""
import sys,os,time,random
_d,CAP,MODE=sys.argv[1],int(sys.argv[2]),sys.argv[3] if len(sys.argv)>3 else 'all'; sys.argv=['x',_d]
import hd0; from hd0 import Q,DD,PP,D3,X1,W1,ONE,mono,pa,pm,ps,c,memo,inner,h,d_,fc,rhod
from objs import *
INS=os.environ.get('INS','true')
def e8(p): return {k+(0,0):v for k,v in p.items()}
def lin(*t):
    r={}
    for p,s in t:
        for k,v in p.items(): r[k]=r.get(k,Q(0))+v*s
    return {k:v for k,v in r.items() if v}
def mul(a,b):
    r={}
    for k,v in a.items():
        for l,u in b.items(): q=tuple(x+y for x,y in zip(k,l)); r[q]=r.get(q,Q(0))+v*u
    return {k:v for k,v in r.items() if v}
sw8=lambda p:{(k[2],k[3],k[0],k[1],k[4],k[5],k[7],k[6]):v for k,v in p.items()}
swo=lambda o:{(b,a):sw8(p) for (a,b),p in o.items()}
def oadd(*t):
    r={}
    for o,s in t:
        for m,p in o.items(): r[m]=lin((r.get(m,{}),Q(1)),(p,s))
    return {m:p for m,p in r.items() if p}
def tab(toks,line,NU3=4):
    """outer-loop polynomial; block 2 slot carries photon/electron `line` if present"""
    keep={0:([1,0,0,0],0),3:([1,0,0,1],1)}; used=(0,)
    if line: keep[1]=([0,1,0,0],0); keep[4]=([1,1,0,1],1); used=(0,1)
    V,m2=geom9(keep,used); N=numer('p',toks,V,m2); nu=[1,int(line),0,NU3,2*int(line),0,0,0,0]; T=[]
    for l,cc in N:
        a=[nu[i]-l[i] for i in range(9)]; a[2]=0; assert min(a)>=0,(l,nu); v=sum(z*pow(DD,i,PP) for i,z in enumerate(cc))*(-1)**(sum(l)%2)%PP
        if v: T.append((tuple(a),v))
    us={i for t,_ in T for i in range(9) if t[i]}; assert all(V[i][2]==0 for i in us); memo.clear()
    return e8(inner([[v[0],v[1],0,-v[3]] if i in us else [0]*4 for i,v in enumerate(V)],m2,T,PP))
c8=e8(c)
I1=lin((tab(['a0',3,'m',3,'a1',4,'a1',3,'a0'],1),2)); I1=sw8(I1)            # A contracted: remaining block goes to slot 2
I2=lin((tab(['a0',3,'a1',4,'a1',3,'m',3,'a0'],1),2))                        # B contracted: remaining block in slot 1
I12=lin((tab(['a0',3,'m',3,'m',3,'a0'],0),4)); 
G1=sw8(tab(['a0',3,'a1',4,'a1',3,'a0'],1)); G2=sw8(G1); G12=tab(['a0',3,'a0'],0); cG=(d_-2)*(d_-2)/(2*(d_-1))
if INS!='true': 
    dl={'half':h-cG,'zero':-cG}[INS]; I12_=I12; I1ins=sw8(tab(['a0',3,'m',3,'a0'],0)) # ; wrong graph coefficient
    Is=lin((tab(['a0',3,'m',3,'a0'],0),2)); I12=lin((I12,Q(1)),(Is,2*dl),(G12,dl*dl)); I1=lin((I1,Q(1)),(G1,dl)); I2=lin((I2,Q(1)),(G2,dl))
fw=e8(pa(W1,mono(fc,w1=1,x1=1))); rho=e8(rhod); osd=lin((fw,1),(rho,1)); fw2,osd2=sw8(fw),sw8(osd)
lead=lambda p:{k:v for k,v in p.items() if k[0]==1}
# identity M + c G = 2I on block 1
def Mrow(p):
    q=Q(4)/(d_+2); r={}
    for t in {k[2:] for k in lead(p)}: r[(0,0)+t]=(p.get((1,0)+t,Q(0))+q*p.get((1,1)+t,Q(0)))/(1+q*fc)
    return {k:v for k,v in r.items() if v}
if INS=='true': assert lin((Mrow(c8),1),(G1,cG),(I1,-1))=={}, 'block identity'
def TA(o,oI):      # T_A of an object with mode1=K, given its insertion object (mode1 free, stored as 'K')
    r={}
    for (a,b),p in o.items(): r=oadd((r,1),({('S',b):lead(p)},1))
    for (a,b),p in oI.items(): r=oadd((r,1),({('S',b):mul(fw,p)},-1),({('F',b):mul(osd,p)},1))
    return r
TB=lambda o,oI:swo(TA(swo(o),swo(oI)))
O=lambda p:{('K','K'):p}
Bc,BI1=TB(O(c8),O(I2)),TB(O(I1),O(I12)); UB,UBI=oadd((O(c8),1),(Bc,-1)),oadd((O(I1),1),(BI1,-1)); TAU=TA(UB,UBI); UV=oadd((UB,1),(TAU,-1))
AB_=TA(Bc,BI1); assert oadd((AB_,1),(swo(TA(swo(TA(O(c8),O(I1))),swo(TA(O(I2),O(I12))))),-1))=={},'AB=BA'
cw=lambda k:2*k[4]+k[5]
def Cface(p,ds,J=2):
    r={}; q=p; f=Q(1)
    for n in range(J+1):
        r=lin((r,Q(1)),({k:v for k,v in q.items() if cw(k)<=J},f)); f=f*Q(-1,n+1); t={}
        for i in ds:
            for k,v in q.items(): z=k[:5]+(k[5]+1,)+((k[6]+1,k[7]) if i==0 else (k[6],k[7]+1)); t[z]=t.get(z,Q(0))+v
        q=t
    return r
def red(p):
    r={}
    def go(k,v):
        for wi,xi,di in ((0,1,6),(2,3,7)):
            if k[wi] and k[di]:
                a=list(k); a[wi]-=1;a[di]-=1;a[xi]+=1; b=a[:]; b[xi]+=1; go(tuple(a),v); go(tuple(b),-v); return
        r[k]=r.get(k,Q(0))+v
    for k,v in p.items(): go(k,v)
    return {k:v for k,v in r.items() if v}
def TC(o):
    r={}
    for m,p in o.items(): r=oadd((r,1),({tuple('F' if q=='K' else q for q in m):Cface(p,[i for i in (0,1) if m[i]=='K'])},1))
    return {m:q for m,q in ((m,red(p)) for m,p in r.items()) if q}
C2=TC(UV)
# D: plain label (3,1) x G_m
def onshell2(o): 
    r={}
    for (a,b),p in o.items(): r=oadd((r,1),({(a,'F' if b=='K' else b):p},1))
    return r
UB_,UBI_=onshell2(UB),onshell2(UBI); dw=lambda k:2*k[0]+k[1]+cw(k)
m1=e8(pa(pa(ps(W1,d_*h),ps(X1,2)),mono(x1=2),-1)); x1b=e8(pa(pa(ONE,mono(-2,x1=1)),mono(1,x1=2))); D38=e8(D3)
GG={m:{(0,0)+k[2:4]+(0,0,0,0):v for k,v in p.items() if k[:2]==(0,0) and k[4:]==(0,2,0,0)} for (_,m),p in UB_.items()}
HH={m:{(0,0)+k[2:4]+(0,0,0,0):v for k,v in p.items() if k[4:]==(0,1,0,0)} for (_,m),p in UBI_.items()}
rest={m:{k:v for k,v in lin((p,1),(mul(GG[m[1]],lin((mul(D38,D38),1),(mul(e8(X1),D38),2))),-1)).items() if dw(k)<=2} for m,p in UB_.items()}
restI={m:{k:v for k,v in p.items() if cw(k)==0} for m,p in UBI_.items()}
Dl={('K',m):mul(mul(g,D38),lin((mul(x1b,D38),1),(m1,1))) for m,g in GG.items() if g}; DI={('K',m):mul(p,D38) for m,p in HH.items() if p}
DA=TA(Dl,DI); Dt=oadd((Dl,1),(DA,-1)); Et=swo(Dt); CD=TC(Dt); CE=swo(CD)
T={'all':[(UV,1),(Dt,-1),(Et,-1),(C2,-1),(CD,1),(CE,1)],'bare':[(O(c8),1)],'uv':[(UV,1)],'noC':[(UV,1),(Dt,-1),(Et,-1)],'noD':[(UV,1),(Et,-1),(C2,-1),(CE,1)],'noE':[(UV,1),(Dt,-1),(C2,-1),(CD,1)],
   'noA':[(UB,1),(oadd((Et,1)),-1),(Dl,-1),(TC(UB),-1),(TC(Dl),1),(CE,1)],'noCD':[(UV,1),(Dt,-1),(Et,-1),(C2,-1)]}
T['noB']=[(swo(o),s) for o,s in T['noA']]
z=Q(8,7)
T['altA']=T['all']+[(TAU,-(z-1))]; T['altC']=T['all']+[(C2,-(z-1))]; T['altD']=T['all']+[(Dt,-(z-1))]; T['altE']=T['all']+[(Et,-(z-1))]
def oldC2():
    A_=lambda p:mul(osd,Mrow(p)); 
    def os_row(p): # study row: lead part + M rho/2, all on-shell
        return lin((lead(p),1),(mul(rho,Mrow(p)),1))
    A=os_row(c8); B=sw8(os_row(sw8(c8))); AB=os_row(B); o={('F','F'):red(lin((Cface(c8,(0,1)),1),(Cface(A,(1,)),-1),(Cface(B,(0,)),-1),(Cface(AB,()),1)))}; return o
if MODE=='oldC': T['oldC']=[(UV,1),(Dt,-1),(Et,-1),(oldC2(),-1),(CD,1),(CE,1)]
if __name__=='__main__' or True:
    if os.environ.get('SHOW'):
        print('block identities hold; C2 classes:',{m:({k[4:6] for k in p},len(p)) for m,p in C2.items()}); print('C2 weight<2 or D0 parts:',{m:{k:v for k,v in p.items() if k[4:6]!=(0,2)} for m,p in C2.items()})
        print('D: G',GG); print('   H (2I)',HH); print('   D-lead not of label form (weights<=2):',{m:len(p) for m,p in rest.items()},{m:sorted({(dw(k),cw(k)) for k in p}) for m,p in rest.items()},' insertion weight-0:',{m:len(p) for m,p in restI.items()})
        print('CD keys',{m:{k[4:6] for k in p} for m,p in CD.items()})
import ser; from ser import ZERO,outer,expm,iv; from ser import S as SER; from ser import m as MON; P=ser.P; KS=ser.K
def npow(x,q):
    iL=iv(x.c[0]); a=[y*iL%P for y in x.c]; r=[1]+[0]*(KS-1)
    for n in range(1,KS): r[n]=iv(n)*sum((q*j-(n-j))*a[j]*r[n-j] for j in range(1,n+1))%P
    return SER(0,r)
QP=(DD-4)*iv(2)%P; NU={0:1,1:1,2:1,3:4,4:2,5:2}
def orderd(terms,w,al):
    R=ser.Ray(w,al,2); tot={}
    for o,s in terms:
        for m,p in o.items(): tot.setdefault(m,{}); 
    for o,s in terms:
        for md,p in o.items():
            q=tot[md]
            for k,v in p.items(): q[k]=(q.get(k,0)+(v*s).v)%P
    grp={}; mw=sum(NU[l]*w[l] for l in w); raw=10**6
    for md,p in tot.items():
        p={k:v for k,v in p.items() if v}
        if not p: continue
        b=R.a[3]
        for i in (0,1):
            if md[i]=='K': b=b+R.d[i]
        r=(R.a[0]+b).inv(); y=b*r; ph=b*y
        for i in (0,1): ph=ph+(R.a[(1,2)[i]] if md[i]=='S' else R.e[i])
        if ph.o<0: continue
        rp,yp=ser.pows(r,8),ser.pows(y,12); gr={}; v=ZERO
        for k,cc in p.items(): gr.setdefault(k[4:6],[]).append((k,cc))
        for ij,l in gr.items():
            t=ZERO
            for (n,yy),cc in outer(*ij).items(): t=t+(rp[n]*yp[yy]).scale(cc)
            u=ZERO
            for k,cc in l:
                a=R.pw[0][k[0]]*R.pw[1][k[1]]*R.pw[2][k[2]]*R.pw[3][k[3]]
                for i in (0,1):
                    if k[6+i]: a=a*R.dp[i][k[6+i]]
                u=u+a.scale(cc)
            v=v+u*t
        ui=r*R.w[0]*R.w[1]; v=v*rp[2]*R.w[0]*R.w[0]*R.w[1]*R.w[1]*npow(ui,QP); c0=ph.c[0] if ph.o==0 else 0; v=v*expm(SER(0,[0]+ph.c[1:]) if ph.o==0 else ph); raw=min(raw,v.o)
        key=(c0,ui.c[0],-ui.o); grp[key]=grp.get(key,ZERO)+v
    return [(min(v.o,10**5)+mw,k[2]) for k,v in grp.items()],raw+mw
