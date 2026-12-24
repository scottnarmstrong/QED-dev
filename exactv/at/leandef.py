"""transcription mod p of the Lean definitions fgTerm, iTerm, bTerm (origin/he6, read only) with their own label tables, against an exported JSON, term by term and exponent by exponent.
 The one step not transcribed literally: gOpPow is replaced by the Gaussian moments (gauss.py)."""
import subprocess,re,sys,random,json,math,ast,collections
from gauss import *
PR=(1<<61)-1; iv=lambda a:pow(a%PR,PR-2,PR); h=iv(2)
def show(f): return subprocess.run(['git','-C','..','show','origin/he6:QED/ThreeLoopE/'+f],capture_output=True,text=True,check=True).stdout
def table(files,name):
    out=[]
    for f in files:
        for m in re.finditer(r'def %s(_?\d+)? : [^\n]*:=\s*\n?\s*(\[.*?\])\s*\n\s*\n'%name,show(f)+'\n\n',re.S):
            t=re.sub(r'\.ofNat (\d+)',r'\1',m.group(2)); t=re.sub(r'\.negSucc (\d+)',lambda z:str(-int(z.group(1))-1),t); out+=ast.literal_eval(re.sub(r'\s+',' ',t))
    assert out,('empty table',name); return out
def mean(labels,nu,line,ext):
    """polynomial in s,c as {(d,c00..c22 powers,s powers)} with r = 2 c"""
    fam=dict(V=[list(l)+[-e] for l,e in zip(line,ext)],m2=[e*e for e in ext],T=[(tuple(n-t for n,t in zip(nu,l)),[Fr(x)*(-1)**(sum(l)%2) for x in c]) for l,c in labels])
    M={a:{'p':a_['m%d'%a]} for a in range(3)}; return scal(stein(toX(collect(fam)),(0,1,2),M,FULL[1]))
from fractions import Fraction as Fr
def gpt(line,ext,al):
    n=len(al); M=[[sum(al[i]*line[i][a]*line[i][b] for i in range(n)) for b in range(3)] for a in range(3)]; b=[sum(al[i]*ext[i]*line[i][a] for i in range(n)) for a in range(3)]
    co=lambda i,j:M[(i+1)%3][(j+1)%3]*M[(i+2)%3][(j+2)%3]-M[(i+1)%3][(j+2)%3]*M[(i+2)%3][(j+1)%3]
    U=sum(M[0][j]*co(0,j) for j in range(3)); s=[sum(co(j,i)*b[j] for j in range(3))*iv(U)%PR for i in range(3)]; c=[co(j,k)*iv(2*U)%PR for j,k in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))]; return U%PR,s,c,sum(b[i]*s[i] for i in range(3))%PR
def ev(P,d,s,c,filt=lambda e:True,der=None):
    pt=[d]+[2*x for x in c]+list(s); t=0
    for e,co in P.to_dict().items():
        e=[int(x) for x in e[:10]]
        if not filt(e): continue
        v=int(co.p)*iv(int(co.q))
        if der is not None:
            if not e[der]: continue
            v*=e[der]; e[der]-=1
        for x,k in zip(pt,e):
            if k: v=v*pow(x%PR,k,PR)%PR
        t+=v
    return t%PR
e3=lambda *r:[list(x) for x in r]; k1,k2,k3,k12,k123,k13,k23=[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,1,1],[1,0,1],[0,1,1]
def fam_i():
    line=[k1,k2,k3,k1,k12,k123,k13,k12,k13]; ext=[0,0,0,1,1,1,1,0,0]; N=mean(table(['SetECertF3iData0.lean','SetECertF3iData1.lean'],'f3iTarget')+table(['SetETraceCompletionHIJ.lean'],'f3iScalelessCompletion'),[1,1,1,3,2,2,2,0,0],line,ext)
    P_=[k1,k2,k3,k1,k2,k23,k3]; PA=[k1,k2,k3,k1,k2,k3,k3]; PB=[k1,k2,k3,k1,k2,k2,k3]; LX={('one',0):line[:7],('a',0):[k1,k2,k3,k1,k12,k3,k3],('b',0):[k1,k2,k3,k1,k2,k2,k13],('one',1):P_,('p',0):P_,('p',1):P_,('a',1):PA,('pa',0):PA,('pa',1):PA,('b',1):PB,('pb',0):PB,('pb',1):PB}
    XM=dict(one=ext,p=ext,a=[0,0,0,1,1,0,0],pa=[0,0,0,1,1,0,0],b=[0,0,0,1,0,0,1],pb=[0,0,0,1,0,0,1]); XE=dict(one=ext,a=XM['a'],b=XM['b'],p=[0,0,0,1,0,0,0]); XE['pa']=XE['pb']=XE['p']
    A=lambda e:e[6]==3; B=lambda e:e[4]==3; Pf=lambda e:e[4]+e[5]+e[6]==4; F=dict(one=lambda e:True,a=A,b=B,p=Pf,pa=lambda e:A(e) and Pf(e),pb=lambda e:B(e) and Pf(e)); DM=dict(one=(),a=(2,),b=(1,),p=(1,2),pa=(1,2),pb=(1,2)); NM=dict(one='',a='A',b='B',p='P',pa='PA',pb='PB')
    def terms(al,d):
        for u in DM:
            for c in (0,1):
                U,s,C,_=gpt(LX[u,c],XM[u][:7],al); f=gpt(LX[u,c],XE[u][:7],al)[3]+sum(al[i] for i in DM[u]); Y=(s[1],s[2])
                if c: pt=([0,Y[0],Y[1]],[0,0,0]+C[3:]); n=(2*s[0]-s[0]**2+d*C[0])*h*(ev(N,d,*pt,F[u],7)-Y[0]*ev(N,d,*pt,F[u],8)-Y[1]*ev(N,d,*pt,F[u],9))
                elif 'p' in u: n=ev(N,d,[s[0],Y[0]*(1-s[0]),Y[1]*(1-s[0])],[C[0],-Y[0]*C[0],-Y[1]*C[0]]+C[3:],F[u])
                else: n=ev(N,d,s,C,F[u])
                yield (NM[u]+('C' if c else '') or '1',f%PR),n%PR,U
    return terms
def fam_g():
    line=[k1,k2,k3,k1,k12,k123,k2,k13,k23]; ext=[0,0,0,1,1,1,1,0,0]; N=mean(table(['SetECertF3gData0.lean','SetECertF3gData1.lean'],'f3gTarget')+table(['SetETraceCompletionDEFG.lean'],'f3gScalelessCompletion'),[1,1,1,2,3,2,2,0,0],line,ext); De=mean(table(['SetEF3gSharpTable.lean'],'fgDelLabels'),[1,1,0,2,3,0,2,0,0],line,ext)
    fam=dict(V=[l+[-e] for l,e in zip(line,ext)],m2=[e*e for e in ext],T=[((0,0,0,1,1,0,1,0,0),[Fr(1)])]); L=scal(stein(toX(collect(fam)),(0,1,2),{a:{'p':a_['m%d'%a]} for a in range(3)},FULL[1]))
    d_,s3,c33=a_['d'],a_['m2'],a_['r22']*half; ND=L*64*(d_-1)*(d_-2)*(8*s3-2*(d_-2)*s3**3+2*(d_-2)*((d_+2)*s3-4)*c33)
    a=[k1,k2,k3,k1,k12,k3,k2]; LX=dict(one=line[:7],a=a,d=a,ad=a,p=[k1,k2,k3,k1,k2,k23,k2],q=[k1,k2,k3,k1,k1,k13,k2],pa=[k1,k2,k3,k1,k2,k3,k2],qa=[k1,k2,k3,k1,k1,k3,k2]); XX=dict(one=ext,d=ext,a=[0,0,0,1,1,0,1],p=[0,0,0,1,0,0,0],q=[0,0,0,0,0,0,1]); XX['ad']=XX['a']; XX['pa']=XX['p']; XX['qa']=XX['q']
    Pf=lambda e:e[4]+e[5]+e[6]==5; Qf=lambda e:e[1]+e[3]+e[6]==5; T=lambda e:True; BS=dict(one=(N,T),a=(N,T),p=(N,Pf),pa=(N,Pf),q=(N,Qf),qa=(N,Qf),d=(ND,T),ad=(ND,T)); MO=dict(a=(1,1,1),pa=(0,1,0),qa=(1,0,0),ad=(0,0,1)); DM=dict(one=(),d=(),a=(2,),ad=(2,),p=(1,2),pa=(1,2),q=(0,2),qa=(0,2)); NM=dict(one='1',a='A',p='P',q='Q',pa='PA',qa='QA',d='D',ad='AD')
    def row(Pf_,m,x,s,C,d):
        P,f=Pf_; v0,v1,e=m; s=[s[0],s[1],x*(e-v0*s[0]-v1*s[1])]; K=x*x*(v0*v0*C[0]+2*v0*v1*C[1]+v1*v1*C[3]); C2=[C[0],C[1],-x*(v0*C[0]+v1*C[1]),C[3],-x*(v0*C[1]+v1*C[3]),K]
        return ev(P,d,s,C2,f,6)   # coefficient of X^1 in (X+K)^n = derivative at K; polynomial in r22 = 2 c33, so d/dc33 = 2 d/dr22 and the 1/2 of fgRow cancels
    def terms(al,d):
        V=al[2]+al[5]; u=iv(V); x=al[5]*u%PR; ff=2+(d*d-4)*x*h; rho=x*(2-x)*(2+(d-2)*x); EX={X:(gpt(LX[X],XX[X],al)[3]+sum(al[i] for i in DM[X]))%PR for X in LX}
        for X in LX:
            U,s,C,_=gpt(LX[X],XX[X],al)
            if X in MO: n=u*row(BS[X],MO[X],x,s,C,d)
            else: n=ev(BS[X][0],d,s,C,BS[X][1])
            if X=='a': D=ev(De,d,s,C); yield ('A:os',EX['d']),D*(u*ff+rho)%PR,U; yield ('A:fw',EX['a']),-u*ff*D%PR,U
            yield (NM[X],EX[X]),n%PR,U
    return terms
def cmp(fn,terms):
    J=json.load(open(fn)); rat=collections.defaultdict(set)
    for t in range(4):
        d=[4,random.randrange(PR),random.randrange(PR),random.randrange(PR)][t]; al=[random.randrange(1,PR) for _ in J['nu']]; e_=lambda p:sum(c*math.prod(pow(a,e,PR) for a,e in zip(al,m)) for m,c in p)%PR
        PV=[e_(p) for p in J['P']]; AV=[e_(a[0])*iv(PV[a[1]])%PR for a in J['atoms']]; A=collections.Counter(); UU={}
        for X in J['terms']:
            v=sum(sum(c*pow(d,k,PR) for k,c in enumerate(co))*math.prod(pow(AV[a],e,PR) for a,e in m) for co,m in X['num']); b0=X['name'].split(':')[0]; k=(X['name'],sum(PV[a]*iv(PV[b]) for a,b in X['ex'])%PR); A[k]+=v*(-1)**(0 if b0=='1' else len(b0)); UU[k]=PV[X['u']]
        L={}
        for k,n,U in terms(al,d):
            if n: L[k]=(n,U)
        A={k:v%PR for k,v in A.items() if v%PR}; assert set(A)==set(L),(sorted(A),sorted(L)); assert all(UU[k]==L[k][1] for k in A),'U'
        for k in A: r=A[k]*iv(L[k][0])%PR; rat[k[0]].add(next((str(Fr(a,b)) for b in range(1,65) for a in (r*b%PR,r*b%PR-PR) if abs(a)<10**6),'not a small constant'))
    print(fn,'scale',J['scale'],'| exported (without sign, with scale) / Lean term:',dict(rat))
if __name__=='__main__':
    for x in sys.argv[1:]: cmp('f3%s.json'%x,dict(i=fam_i,g=fam_g)[x]())
