"""Item 18: every product letter of densities.txt, integrated over its electron parameters at fixed (a0,a1), exact, d symbolic.
Normal form of one factor: f=total electron parameter, V=a+f, E=f^2/V=V-2a+a^2/V.  h_j=int_0^inf V^{-d/2-j}e^{-E}df obeys
   a^2 h_{j+2} = h_j+(d/2+j)h_{j+1}-a^{-d/2-j}   (total derivative)  -> basis h0,h1,b=a^{-d/2}.   exp(-a): Beta integrals -> basis x=a^{-d/2}e^{-a}.
Coefficients in Q(d)[a^+-1]."""
from flint import fmpq_mpoly_ctx,Ordering,fmpq
import functools,re
from math import factorial
from dparse import *
C=fmpq_mpoly_ctx.get(['d'],Ordering.degrevlex); d,=C.gens(); H=fmpq(1,2); one=C.constant(1); zero=C.constant(0)
KMAX=9
DG=one
for k in range(-3,KMAX): DG*=d*H+k           # global denominator of the Beta integrals
class E(dict):    # {(basis,power of a):poly in d} , implicitly over DG
    def ad(s,k,v):
        v=s.get(k,zero)+v
        if v==0: s.pop(k,None)
        else: s[k]=v
def scale(x,c,s=0):
    r=E()
    for (b,n),v in x.items(): r.ad((b,n+s),v*c)
    return r
def plus(*L):
    r=E()
    for x in L:
        for k,v in x.items(): r.ad(k,v)
    return r
@functools.lru_cache(None)
def hj(j):
    if j==0: return E({('h0',0):DG})
    if j==1: return E({('h1',0):DG})
    if j>1:
        q=j-2; return scale(plus(hj(q),scale(hj(q+1),d*H+q),E({('b',-q):-DG})),one,-2)
    return plus(scale(hj(j+2),one,2),scale(hj(j+1),-(d*H+j)),E({('b',-j):DG}))
@functools.lru_cache(None)
def soft(i,j):  # int f^i V^{-p-j} e^{-E}
    return hj(j) if i==0 else plus(soft(i-1,j-1),scale(soft(i-1,j),-one,1))
@functools.lru_cache(None)
def damp(i,j):  # int f^i V^{-p-j} df e^{-a} = a^{i+1-j} a^{-p} i!/((p+j-i-1)...(p+j-1)) 
    den=one
    for k in range(j-i-1,j): den*=d*H+k
    q,m=divmod(DG,den); assert m==0,(i,j); return E({('x',i+1-j):q*factorial(i)})
B=fmpq_mpoly_ctx.get(['r00','r01','r11','y0','y1','K1','d'],Ordering.degrevlex)
def Mdict(s):
    M=eval(ex(s),dict(zip(['r00','r01','r11','y0','y1','K1','d'],B.gens()),fmpq=fmpq)); r={}
    for e,c in M.to_dict().items():
        e=[int(x) for x in e]; k=tuple(e[:6]); r[k]=r.get(k,zero)+d**e[6]*c
    return r
class P2(dict):   # two-photon normal form {(b0,n0,b1,n1):poly} over DG^2
    def ad(s,k,v):
        v=s.get(k,zero)+v
        if v==0: s.pop(k,None)
        else: s[k]=v
def tens(x,y,c=one):
    r=P2()
    for (b,n),v in x.items():
        for (e,m),w in y.items(): r.ad((b,n,e,m),v*w*c)
    return r
def psum(L):
    r=P2()
    for x in L:
        for k,v in x.items(): r.ad(k,v)
    return r
def sym(x):
    r=P2()
    for (b,n,e,m),v in x.items(): r.ad((b,n,e,m),v*H); r.ad((e,m,b,n),v*H)
    return r
def letter(g,t):
    """returns integrated letter (with sign, c)."""
    U=[u.strip() for u in t['U'].split(';')]; assert len(U)==2,t['name']
    E_=split(t['E'].replace(' ',' ')) ; e0=e1=None
    def side(u): return 0 if 'a0' in u else 1
    dampd=set()
    for s in ([t['E']] if t['E']=='(a0 + a1)' else E_):
        s=s.strip()
        if s=='(a0 + a1)': dampd|={0,1}
        elif s=='(a0)': dampd.add(0)
        elif s=='(a1)': dampd.add(1)
    s0=next(u for u in U if 'a0' in u); s1=next(u for u in U if 'a1' in u); n0=s0.count('+'); n1=s1.count('+')   # number of electron lines
    nu=t['nu']; el0=re.findall('a[345]',s0); el1=re.findall('a[345]',s1)
    def wt(el):   # int over the split of prod a^{nu-1} at fixed total f: f^{sum nu-1}*prod (nu-1)!/(sum nu -1)!  ; power, coefficient
        S=sum(nu[x] for x in el); c=fmpq(1)
        for x in el: c*=factorial(nu[x]-1)
        return S-1,c/factorial(S-1)
    p0,c0=wt(el0); p1,c1=wt(el1); f0=damp if 0 in dampd else soft; f1=damp if 1 in dampd else soft
    # check E pieces of undamped side are f^2/V and y_i=f/V
    for v,s in t['vars'].items():
        if v=='y0': assert s.replace('(','').replace(')','')==(' + '.join(el0)+'/'+s0),(s,s0)
        if v=='y1': assert s.replace('(','').replace(')','')==(' + '.join(el1)+'/'+s1),(s,s1)
    r=P2(); cc=fmpq(1,2) if t['c']=='1/2' else fmpq(1)
    for (r00,r01,r11,y0,y1,k1),v in Mdict(t['M']).items():
        assert r01==0
        x=f0(p0+y0,r00+y0); y=f1(p1+y1+k1,r11+y1+k1); 
        if k1: y=scale(y,one,k1)
        z=tens(x,y,v*(c0*c1*cc*t['sign']))
        for k,w in z.items(): r.ad(k,w)
    return r
# one-loop densities (from my own numerators, num2l.py)
def one_loop(kind,ins):
    import num2l as N
    hi,num=N.common(N.numer('1a',kind,ins)); nu3=hi[2]; X={}
    # mean at one loop: K0-> and D3 polynomials ; <z z>=r/2 delta, k=z-y p, p^2=-1 : by parameter derivatives of V^{-d/2}e^{-E}
    A=fmpq_mpoly_ctx.get(['a','f','d'],Ordering.degrevlex); a,f,dd=A.gens(); V=a+f; F=f*f
    @functools.lru_cache(None)
    def W(m,n):
        if m==n==0: return A.constant(1),0
        i=0 if m else 1; P,k=W(m-1,n) if m else W(m,n-1); dV=V.derivative(i); dF=F.derivative(i); dP=P.derivative(i)
        return -(dP*V*V-P*dV*V*k)+P*(dd*H*dV*V+dF*V-F*dV),k+2
    r=E()
    for e,c in num.to_dict().items():
        e=[int(x) for x in e]; assert e[2]==e[4]==e[5]==0; P,k=W(e[1],e[3])
        for q,v in P.to_dict().items():
            q=[int(x) for x in q]; s=scale(soft(q[1]+nu3-1,k),d**(q[2]+e[0])*(c*v/factorial(nu3-1)),q[0]); r=plus(r,s)
    return r
def J(b,extra=0): return scale(soft(b-1,0),one*fmpq(1,factorial(b-1)))
def eq(x,y): return dict(psum([x,{k:-v for k,v in y.items()}]))=={}
if __name__=='__main__':
    F11=scale(one_loop('t',0),one*fmpq(1,8)); F11p=scale(one_loop('t',1),one*fmpq(-1,8)); m1=scale(one_loop('S',0),one*fmpq(-1,4)); S1p=scale(one_loop('S',1),one*fmpq(1,4))
    print('F11',{k:str(divmod(v,DG)[0]) for k,v in F11.items()}); print('m1',{k:str(divmod(v,DG)[0]) for k,v in m1.items()})
    pp=d*H*(d*H-1); V1=E({('x',1):divmod(DG*(d-2)**2*H,pp)[0]}); Q1=E({('x',1):divmod(DG*d**2*H,pp)[0]}); J12=J(2); S1=scale(J12,-4*one); J11=J(1); J13=J(3)
    Bp=scale(soft(1,1),-one,1)      # B'(a) = -int (a f/V) V^{-p}e^{-E}
    D=parse(); 
    for key in D:
        print('##',*key); L={}
        for t in D[key]:
            if ';' in t['U']: L[t['name']]=letter(key[1],t)
        globals()['L'+key[0]+key[1]]=L
    a,b=Lj2f2a,Lj2f2b
    def comb(*L): return sym(psum([P2({k:v*c for k,v in tens(x,y).items()}) for c,x,y in L]))
    T=lambda L,*n:sym(psum([L[i] for i in n]))
    chk=[('j2 f2a A,B',T(a,'A','B'),comb((-16,V1,F11))),('j2 f2a PA,PB',T(a,'PA','PB'),comb((16,V1,V1))),('j2 f2a C,E',T(a,'C','E'),comb((-16,S1,F11))),('j2 f2a CA,EB',T(a,'CA','EB'),comb((16,S1,V1))),
     ('j2 f2a DC,DE',T(a,'DC','DE'),comb((8*32,J12,J12))),
     ('j2 f2b AS',T(b,'AS'),comb((8,V1,F11))),('j2 f2b AF',T(b,'AF'),comb((-8,m1,F11p))),('j2 f2b PAS',T(b,'PAS'),comb((-8,V1,V1))),('j2 f2b CAS',T(b,'CAS'),comb((-8,S1,V1))),
     ('j2 f2b C+CAF',T(b,'C','CAF'),comb((8,S1,F11))),('j2 f2b DA',T(b,'DA'),comb((256,J13,J11))),('j2 f2b DAC+DC',T(b,'DAC','DC'),comb((8*16,J12,J12),(8*32,J12,Bp)))]
    # y2: self-energy; expected  y2 = h2 + h1 Q1 + (Q2 - W2) - (h1+Q1-W1) W1,  h1=-m1, h2 = bare2 + (mass insertion)
    p,q=Ly2f2a,Ly2f2b; neg=lambda x:scale(x,-one)
    for nm,L in(('y2 f2a',p),('y2 f2b',q)):
        for l in L: print(nm,l,{k:str(divmod(v,DG**2)[0]) if divmod(v,DG**2)[1]==0 else 'frac' for k,v in L[l].items()} if len(L[l])<7 else len(L[l]))
    chk+=[('y2 f2a A,B  = 4*V1*(m1) *c',T(p,'A','B'),comb((8,V1,m1))),('y2 f2b AS',T(q,'AS'),comb((-4,V1,m1))),('y2 f2b AF',T(q,'AF'),comb((4,m1,S1p)))]
    W1=V1; chk+=[('y2 f2b PAF',T(q,'PAF'),comb((-4,m1,Q1))),('y2 PA+PB+PAS = 4(W1^2-Q1 W1)',sym(psum([p['PA'],p['PB'],q['PAS']])),comb((4,W1,W1),(-4,Q1,W1)))]
    # P letters = part of the bare M of highest r-degree (all line numerators internal, p and masses dropped)
    for key,deg in((('j2','f2a'),4),(('j2','f2b'),3),(('y2','f2a'),1),(('y2','f2b'),2)):
        t={z['name']:z for z in D[key]}; M=Mdict(t['1']['M']); mx=max(sum(k[:3]) for k in M); print(key,'P = top r-degree part:',mx==deg and Mdict(t['P']['M'])=={k:v for k,v in M.items() if sum(k[:3])==mx})
    for n,x,y in chk: print(n,'exact:',eq(x,y),'' if eq(x,y) else f'terms {len(x)} {len(y)}')
