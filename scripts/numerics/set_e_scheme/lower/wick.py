"""Pointwise (fixed a0,a1; electrons integrated) tests, own Wick code, natural (unlifted) numerators, any d.
Sign: the factor -1 of every propagator is dropped, F1 has one electron line more, so equality here means F1=-slope, V#=-W# in the usual sign.
R2: F1(a) = -slope of the self-energy at the shell, per skeleton.   R1: V#(a) = -W#(a) (massless, zero external momentum).
q_e=z_e+eta_e p, <z_i^m z_j^n>=-(r_ij/2) g^mn, eta_3=1-y0, eta_4=1-y0-y1, eta_5=1-y1, p^2=s."""
import itertools,functools,numpy as np
from flint import fmpq_mpoly_ctx,Ordering,fmpq
R=fmpq_mpoly_ctx.get(['d','s','r00','r01','r11','n3','n4','n5'],Ordering.degrevlex); d,s,r00,r01,r11,n3,n4,n5=R.gens(); Z=R.constant(0)
inc={'3':(1,0),'4':(1,1),'5':(0,1)}; et={'3':n3,'4':n4,'5':n5}
def cov(e,f): a,b=inc[e],inc[f]; return (r00*(a[0]*b[0])+r01*(a[0]*b[1]+a[1]*b[0])+r11*(a[1]*b[1]))*fmpq(-1,2)
IDX='abcdefghijklmoquvwxy'
@functools.lru_cache(None)
def tr(w):   # w: string of 'p' and paired indices
    n=len(w)
    if n%2: return Z
    if not n: return R.constant(4)
    pos={};b=None
    for i,t in enumerate(w):
        if t in pos:
            if b is None or i-pos[t]<b[1]-b[0]: b=(pos[t],i)
        pos[t]=i
    if b:
        A,X,B=w[:b[0]],w[b[0]+1:b[1]],w[b[1]+1:]; m=len(X); fac=s if w[b[0]]=='p' else d
        if w[b[0]]=='p' and m==0: return tr(A+B)*s
        r=tr(A+X+B)*(fac if w[b[0]]!='p' else s)*(-1)**m
        for k in range(m):
            if w[b[0]]=='p': # p X p : move p through: p x = 2 p.x - x p ; contracted-index partner becomes p
                rest=X[:k]+X[k+1:]; c=(-1)**k*2; q=X[k]
                # term 2 p.x_k * x_0..^k.. p
                if q=='p': r+=tr(A+rest+'p'+B)*s*c
                else: r+=tr((A+rest+'p'+B).replace(q,'p',1))*c
            else: r+=tr(A+X[k]+X[:k]+X[k+1:]+B)*2*(-1)**(m-1-k)
        return r
    raise ValueError(w)
def match(L):
    if not L: yield []; return
    a=L[0]
    for i in range(1,len(L)):
        for m in match(L[1:i]+L[i+1:]): yield [(a,L[i])]+m
def wick(word,mass):
    """word: tokens 'S3' etc. (line), others literal strings. mass True: q-slash+1, else massless z only (eta p kept if 'P' requested)"""
    li=[i for i,t in enumerate(word) if t[0]=='S']; r=Z
    for ch in itertools.product(*[('z','p','1') if mass=='full' else mass]*len(li)):
        zs=[i for i,c in zip(li,ch) if c=='z']
        if len(zs)%2: continue
        co=R.constant(1); w=list(word)
        for i,c in zip(li,ch):
            if c=='p': co*=et[word[i][1]]; w[i]='p'
            elif c=='1': w[i]=''
        for m in match(zs):
            c=co; v=list(w)
            for k,(i,j) in enumerate(m): x='ghijkl'[k]; v[i]=x; v[j]=x; c=c*cov(word[i][1],word[j][1])
            r+=tr(''.join(v))*c
    return r
CH={'2a':['x','3','y','4','x','5','y'],'2b':['x','3','y','4','y','3','x']}
def F1(g):    # {line duplicated: polynomial}
    o={}
    for i in(1,3,5):
        w=CH[g]; v=['S'+t if t in '345' else t for t in w[:i+1]+['m']+w[i:]]
        # tr(H g_m H V^m)/8 -> average with p
        full=[('p','m','p'),('p','m',''),('','m','p'),('','m','')]; r=Z
        for a in full: r+=wick([t for t in a if t]+v,'full')
        o[w[i]]=o.get(w[i],Z)+r*fmpq(1,8)
    return o
def Vs(g):    # massless: tr(g_m V^m)/(4 d), returned times d
    o={}
    for i in(1,3,5):
        w=CH[g]; v=['S'+t if t in '345' else t for t in w[:i+1]+['m']+w[i:]]; o[w[i]]=o.get(w[i],Z)+wick(['m']+v,('z',))*fmpq(1,4)
    return o
def Sg(g):
    v=['S'+t if t in '345' else t for t in CH[g]]; return wick(['p']+v,'full')*fmpq(1,4),wick(v,'full')*fmpq(1,4)     # s A , B
def Ws(g):    # massless coefficient A(0): terms with exactly one eta p
    v=['S'+t if t in '345' else t for t in CH[g]]; r=wick(['p']+v,('z','p'))
    r1=Z
    for e,c in r.to_dict().items():
        if int(e[5])+int(e[6])+int(e[7])==1:
            assert int(e[1])==1; m=list(map(int,e)); m[1]=0; r1+=R.from_dict({tuple(m):c})
    return r1*fmpq(1,4)
def num(P): 
    it=[(tuple(map(int,e)),float(int(c.p))/float(int(c.q))) for e,c in P.to_dict().items()]
    def f(*v):
        t=0
        for e,c in it:
            x=c
            for q,k in zip(v,e):
                if k: x=x*q**k
            t=t+x
        return t
    return f
def geom(a0,a1,l3,l4,l5):
    A0=a0+l3+l4;A1=a1+l4+l5;U=a0*a1+a0*(l4+l5)+a1*(l3+l4)+l3*l4+l3*l5+l4*l5; h0=l3+l4;h1=l4+l5   # U without cancellation
    y0=(h0*A1-l4*h1)/U; y1=(h1*A0-l4*h0)/U
    # eta without cancellation: 1-y0 = (a0*A1 + l4*... )/U
    n3_=(a0*(a1+l4+l5)-0*l4+a1*0)/U  # corrected below
    F=(l3+l4)*(l3*A1+l4*a1)+(l4+l5)*(l5*A0+l4*a0)
    return U,A1/U,-l4/U,A0/U,y0,y1,F/U
if __name__=='__main__':
    import sys
    pol={g:(F1(g),Vs(g),Sg(g),Ws(g)) for g in('2a','2b')}
    print({g:(sum(len(x) for x in v[0].values()),sum(len(x) for x in v[1].values()),len(v[2][0]),len(v[2][1]),len(v[3])) for g,v in pol.items()})
    hh=float(sys.argv[1]) if len(sys.argv)>1 else .3
    for D in (3.7,4.2371,4.0):
      for a0,a1 in((1.,1.),(.05,2.),(8.,.6)):
        for g in('2a','2b'):
          f1,vs,(sA,B),W=pol[g]; n=3 if g=='2a' else 2
          def grid(lo,hi):
              x=np.arange(lo,hi,hh); G=np.meshgrid(*[x]*n,indexing='ij'); e=[np.exp(t) for t in G]; w=hh**n
              for t in e: w=w*t
              return e,w
          def run(massive):
              e,w=grid(-26,5.5) if massive else grid(-26,42)
              if g=='2a': l3,l4,l5=e; base=w; lift=dict(zip('345',(l3,l4,l5)))
              else: l3,l4=e; l5=0*l3; base=w*l3; lift={'3':l3/2,'4':l4}      # double line 3: weight l3; duplicated again: l3^2/2
              U,R0,R1,R2,y0,y1,E=geom(a0,a1,l3,l4,l5); T=l3+l4+l5; g0=base*U**(-D/2); v=(D,1.,R0,R1,R2,1-y0,1-y0-y1,1-y1)
              if massive:
                  x=np.exp(-E); L=sum(np.sum(num(P)(*v)*g0*lift[k]*(1 if g=='2a' else 1)*x) for k,P in f1.items())
                  # slope = A+2(A'+B'), sA(s)=s*A -> A'=(sA)'-sA at s=1
                  dE=E-T; q=lambda P:num(P)(*v); dq=lambda P:q(P.derivative(1))-dE*q(P)
                  return L,np.sum(g0*x*(q(sA)+2*(dq(sA)-q(sA)+dq(B))))
              return sum(np.sum(num(P)(*v)*g0*lift[k]) for k,P in vs.items())/D, np.sum(g0*num(W)(*v))
          a,b=run(True); c,e=run(False); print(f'd={D} a=({a0},{a1}) {g}: F1 {a:+.10f} Sigma-slope {b:+.10f} rel.diff {abs(a-b)/abs(b):.0e} | V# {c:+.10f} W# {e:+.10f} rel.diff {abs(c-e)/abs(e):.0e}',flush=True)
