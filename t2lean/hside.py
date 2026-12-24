"""hand transcription of SetEF3hSharpDefs (9c14e9c) mod p; tables parsed from the Lean files. MUT: fshape4 (d=4 block shape), swapAD (A after D: T_A of the D letter in place of T_D of the A row, C-term unchanged), noCAD, nocompl"""
import glob; from leanside import *; from leanside import H
def tabs():
    D=lean.defs([H+'/h.Table.lean'],r'fhTab(?:N\d+|AB?)'); return dict(N=[t for k in sorted(D) if k[5]=='N' for t in D[k]],A=D['fhTabA'],AB=D['fhTabAB'])
h2=inv(2)
class Lean:
    def __init__(s,d,al): s.d,s.al=d%P,al[:6]; s.T=tabs(); s.pre=pre(s.al,[1,1,1,4,2,2]); print('table rows',{k:len(v) for k,v in s.T.items()}); s.blk(s.al)
    def blk(s,al): s.a=al; s.v=(inv(al[1]+al[4]),al[4]*inv(al[1]+al[4])%P,inv(al[2]+al[5]),al[5]*inv(al[2]+al[5])%P)
    def gauss(s,r,m,n):
        if n%2: return 0
        q=(-1)**(n//2)*pow(r,m+n//2,P)
        for t in range(n//2): q=q*(h2+t)%P
        for t in range(m): q=q*(s.d*h2+n//2+t)%P
        return q%P
    def mom(s,b):
        r=inv(s.a[0]+b); y=b*r%P; memo={}
        def A(i,j,m,n):
            k=(i,j,m,n)
            if k not in memo: memo[k]=(s.gauss(r,m,n) if i==j==0 else A(0,j-1,m+1,n)+2*(1-y)*A(0,j-1,m,n+1)+(2*y-y*y)*A(0,j-1,m,n) if i==0 else A(i-1,j,m+1,n)-2*y*A(i-1,j,m,n+1)-y*y*A(i-1,j,m,n))%P
            return memo[k]
        return lambda i,j:A(i,j,0,0)
    def momC(s,dl,M): return lambda i,j:((M(i,j) if 2*i+j<=2 else 0)-(dl*M(i,j+1) if 2*i+j<=1 else 0)+(dl*dl*h2*M(i,j+2) if 2*i+j==0 else 0))%P
    def ev(s,v,M,l): return sum(sum(z*pow(s.d,i,P) for i,z in enumerate(c))*pow(v[0],t[0],P)%P*pow(v[1],t[1],P)%P*pow(v[2],t[2],P)%P*pow(v[3],t[3],P)%P*M(t[4],t[5]) for t,c in l)%P
    def F(s,x): d=4 if MUT=='fshape4' else s.d; return (2+(d*d-4)*x*h2)%P
    def H_(s,w,x): d=4 if MUT=='fshape4' else s.d; return (w*s.F(x)+x*(2-x)*(2+(d-2)*x))%P
    def uv(s,S,p,q,M):
        v=s.v; vs=(v[2],v[3],v[0],v[1]); T=s.T; N=lambda l:s.ev(v,M,l); N1=lambda l:s.ev(vs,M,l); t1=lambda l:[t for t in l if t[0][0]==1]; t2=lambda l:[t for t in l if t[0][2]==1]
        f1=v[0]*s.F(v[1]); f2=v[2]*s.F(v[3]); H1=s.H_(v[0],v[1]); H2=s.H_(v[2],v[3])
        k=(S,p,q)
        if k==('1',1,1): return N(T['N'])
        if k==('A',1,1): return H1*N(T['A'])
        if k==('A',0,1): return N(t1(T['N']))-f1*N(T['A'])
        if k==('B',1,1): return H2*N1(T['A'])
        if k==('B',1,0): return N(t2(T['N']))-f2*N1(T['A'])
        if k==('AB',1,1): return H1*H2*N(T['AB'])
        if k==('AB',1,0): return H1*(N(t2(T['A']))-f2*N(T['AB']))
        if k==('AB',0,1): return H2*(N1(t2(T['A']))-f1*N(T['AB']))
        if k==('AB',0,0): return N(t1(t2(T['N'])))-f1*N(t2(T['A']))-f2*N1(t2(T['A']))+f1*f2%P*N(T['AB'])
        return 0
    def G(s,q,w,x): d=s.d; return 64*(d-1)*((d*d-4)*w*x-4*(d-2)*w-2*(d-2)*x**3+8*x)%P if q else -64*(d-1)*(d-2)*w*((d+2)*x-4)%P
    def nD(s,p,q,M):
        w1,x1,w2,x2=s.v; return s.G(q,w2,x2)*((1-x1)**2*M(0,2)+(s.d*w1*h2+2*x1-x1*x1)*M(0,1)) if p else 0
    def nAD(s,p,q,M):
        w1,x1,w2,x2=s.v; o=(s.d*w1*h2+2*x1-x1*x1)
        return s.G(q,w2,x2)*o*M(0,1) if p else 0
    def dl(s,a,b): al=s.a; return ((al[1]*al[4]*s.v[0] if a else 0)+(al[2]*al[5]*s.v[2] if b else 0))%P
    def shape(s,b,n):
        al=s.a; out=[]; U=(al[1]+al[4])*(al[2]+al[5])%P*(al[0]+b)%P
        for p in (0,1):
            for q in (0,1):
                E=(b*b*inv(al[0]+b)+(al[4]**2*s.v[0] if p else al[1])+(al[5]**2*s.v[2] if q else al[2]))%P; out.append((s.pre*inv(U*U)%P*(s.d-2)%P*(n(p,q)%P)%P,E,U))
        return out
    def termUv(s,S): b=(s.a[3]+s.dl('A' not in S,'B' not in S))%P; M=s.mom(b); return s.shape(b,lambda p,q:s.uv(S,p,q,M))
    def termC(s,S): b=s.a[3]; M=s.momC(s.dl('A' not in S,'B' not in S),s.mom(b)); return s.shape(b,lambda p,q:s.uv(S,p,q,M))
    def termD(s): b=(s.a[3]+s.dl(1,0))%P; M=s.mom(b); return s.shape(b,lambda p,q:s.nD(p,q,M))
    def termCD(s): b=s.a[3]; M=s.momC(s.dl(1,0),s.mom(b)); return s.shape(b,lambda p,q:s.nD(p,q,M))
    def termAD(s): b=s.a[3]; M=s.mom(b); return s.shape(b,lambda p,q:s.nAD(p,q,M))
    def termCAD(s): b=s.a[3]; M=s.momC(0,s.mom(b)); return s.shape(b,lambda p,q:s.nAD(p,q,M))
    def swapped(s,f): s.blk([s.al[i] for i in (0,2,1,3,5,4)]); r=f(); s.blk(s.al); return r
    def bare(s):    # literal fhBare from the labels
        L=[e1,e2,e3,e1,s12,s13,s12,s13,s23]; e=[0,0,0,1,1,1,0,0,0]; nu=[1,1,1,4,2,2,0,0,0]; al=s.al+[0]*3; S,C,U,F_=pt(L,e,al); g=globals()['G']('h',L,e,nu,s.d); R=Ring(1)
        return [(s.pre*inv(U*U)%P*g.mean(R,[[z] for z in S],[[z%P] for z in C],nu,labels('h'))[0]%P,F_,U)]
