"""Normal form of the 16-component system in t at one end, exact over Q.  usage: t_normal_form.py AT ORDERS OUT%d.pkl   (AT 0: t = infinity, 1: t = s)"""
import os,sys,re,pickle,ast,time
from flint import fmpq_poly,fmpq_mat,fmpq,fmpz_mat
C_='';AT,NS=int(sys.argv[1]),int(sys.argv[2]);t0=time.time()
L=open(os.environ['QED_DIR']+'/FourLoop/SetTwoB/TwinSpaceTeleSystem.lean').read();LB=open(os.environ['QED_DIR']+'/FourLoop/SetTwoB/TwinSpaceTeleBase.lean').read()
FAC=ast.literal_eval(re.search(r'def factors : List Poly₂ := (\[.*?\]\]\])',LB,re.S).group(1));assert len(FAC)==11
X=fmpq_poly([0,1]);u=fmpq(1,3);s=fmpq(4,3);n=16
v2=lambda p:sum((fmpq_poly(a)*u**i for i,a in enumerate(p) if a),fmpq_poly([]))         # polynomial in t
def frac(top,den,pows):
    a=fmpq_poly([1]);b=fmpq_poly([den])
    for p in top:a*=v2(p)
    for f,e in zip(FAC,pows):b*=v2(f)**e
    g=a.gcd(b);return a//g,b//g
ST={}                                                    # d/dt state_c = sum_j ST[c,j] state_j
for c in range(16):
    m=re.search(r'def second%d : Comb := (\[.*?)(?=\n\n)'%c,L,re.S).group(1);l=ast.literal_eval(m.replace('⟨','(').replace('⟩',')').replace('\n',' '))
    for j,(top,den,pw_) in l:
        a,b=frac(top,den,pw_)
        if (c,j) in ST:a0,b0=ST[c,j];a,b=a*b0+a0*b,b*b0;g=a.gcd(b);a,b=a//g,b//g
        ST[c,j]=(a,b)
rev=lambda f,d:fmpq_poly([f[d-i] for i in range(d+1)])
M={}
for k,(a,b) in ST.items():
    if a==0:continue
    if AT==1:M[k]=(a(X+s),b(X+s))
    else:da,db=a.degree(),b.degree();num,de=-rev(a,da),rev(b,db);e=db-da-2;num,de=(num*X**e,de) if e>=0 else (num,de*X**-e);M[k]=(num,de)   # d/dx = -x^-2 d/dt
src=open('end_lattice.py').read()
hdr=src[src.index("val=lambda f"):src.index("ds=pq")].replace("s=fmpq_poly([1,-1]) if at else X;a,b=a(s),b(s);","").replace("CUT=S+7","CUT=S+20")
mid=src[src.index("Rk=[FM(lambda i,j:Rr"):src.index("s2=lambda ms")].replace("min(KM,14)","KM")
n=16;at=AT;KBIG=NS;MBIG=NS+20;MM_=max(40,NS+20);KM=NS;G={};J=(fmpq_poly([1]),fmpq_poly([1]));pq=lambda z:z
exec(hdr);exec(mid)
nil_=m
# S(x) = x^-S * sum S_k x^k,  S_k = sum_a P_a (T B)_{k-a}
Sk=[]
for k in range(NS):
    m=O
    for a in range(len(Pk)):
        if 0<=k-a<len(S_):m=m+Pk[a]*S_[k-a]
    Sk.append(m)
# exact check of  x^SH (x S_' - S S_ - Lam S_) + S_ A =0 , A=x^SH M x ; to order NS-SH
Ak=[FM(lambda i,j:(A[i,j][k] if (i,j) in A and A[i,j].degree()>=k else fmpq(0))) for k in range(NS)];bad=None
for k in range(NS):
    m=O
    for a in range(k+1):m=m+Sk[a]*Ak[k-a]
    if k>=SH:
        q=k-SH;m=m+Sk[q]*fmpq(q-S)
        for a in range(min(q+1,len(Nk))):m=m-Nk[a]*Sk[q-a]
    if m!=O:bad=k;break
print('AT',['t=oo, x=1/t','t=s, x=t-s'][AT],'pole p',S,'SH',SH,'| system for S exact up to order',(NS if bad is None else bad),'of',NS)
fr=lambda z:'%s'%z
Lam=res
pickle.dump(dict(Sk=[[str(z) for z in m.entries()] for m in Sk],ev=[str(z) for z in ev],S=S,SH=SH,Lam=[str(z) for z in Lam.entries()],nil=nil_,M={k:([str(z) for z in a.coeffs()],[str(z) for z in b.coeffs()]) for k,(a,b) in M.items()}),open(sys.argv[3]%AT,'wb'))
print('exponents',[str(z) for z in ev],'max bits',max(abs(int(z.p)).bit_length() for z in Sk[-1].entries()),round(time.time()-t0,1),'s')
