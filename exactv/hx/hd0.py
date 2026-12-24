"""f3h outer-loop representation at generic d (mod p): structure of the C and D faces. python3 hd0.py d"""
import sys; DD=int(sys.argv[1]); PP=(1<<61)-1
class Q:
    __slots__=('v',)
    def __init__(s,a=0,b=1):
        a=a.v if isinstance(a,Q) else a; s.v=a%PP if b==1 else a*pow(b,PP-2,PP)%PP
    def __add__(s,o): return Q(s.v+(o.v if isinstance(o,Q) else o))
    __radd__=__add__
    def __sub__(s,o): return Q(s.v-(o.v if isinstance(o,Q) else o))
    def __mul__(s,o): return Q(s.v*(o.v if isinstance(o,Q) else o))
    __rmul__=__mul__
    def __neg__(s): return Q(-s.v)
    def __truediv__(s,o): return s*Q(1,o.v if isinstance(o,Q) else o)
    def __bool__(s): return s.v!=0
    def __eq__(s,o): return s.v==(o.v if isinstance(o,Q) else o%PP)
    def __hash__(s): return s.v
    numerator=property(lambda s:s.v); denominator=1
    def __repr__(s):
        for b in range(1,400):
            a=(s.v*b+PP//2)%PP-PP//2
            if abs(a)<10**8: return f'{a}/{b}' if b>1 else str(a)
        return str(s.v)
import fractions; _F=fractions.Fraction; fractions.Fraction=Q
import rb2; rb2.DIM=DD; from rb2 import *
import ser,inspect
exec(inspect.getsource(ser.outer).replace('(4+2*(n-1))','(DD+2*(n-1))'),dict(ser.__dict__,DD=DD),_t:={}); 
_g=dict(ser.__dict__,DD=DD); exec(inspect.getsource(ser.outer).replace('(4+2*(n-1))','(DD+2*(n-1))'),_g); ser.outer=_g['outer']; ser._o.clear()
fractions.Fraction=_F
import uv
_fm=uv.Fam('h',DD); V,m2,nu_,TT=_fm.pr; memo.clear(); c=inner(V,m2,TT,uv.P)
sel=lambda p,f:{k:v for k,v in p.items() if f(k)}
sw=lambda k:(k[2],k[3],k[0],k[1])+k[4:]
swp=lambda p:{sw(k):v for k,v in p.items()}
h=Q(1,2); d_=Q(DD)
rhod=pm(pa(ps(X1,2),mono(x1=2),-1),pa(ONE,ps(X1,(d_-2)*h)))     # rho_d/2 = x(2-x)(1+(d-2)x/2)
fc=(d_*d_-4)*h*h                                                    # f_d/2 = 1+fc x
import os
if os.environ.get('MASS4'): fc=Q(3); rhod=pm(pa(ps(X1,2),mono(x1=2),-1),pa(ONE,X1))    # control: d=4 mass shape at generic d
SHG=os.environ.get('SHAPE','g')=='g'; QS=Q(4)/(d_+2) if SHG else Q(2,3)      # non-mass shape ((d+2)x-4) or (3x-2)
def Mof(p):    # w1-part = w1[(1+fc x)M+(3x-2)N]
    M={}; r={k for k in p if k[0]==1}; assert all(k[1]<=1 for k in r)
    for t in {k[2:] for k in r}:
        a,b=p.get((1,0)+t,Q(0)),p.get((1,1)+t,Q(0)); add(M,(0,0)+t,(a+QS*b)/(1+QS*fc))
    return M
def Aos(p): return pa(sel(p,lambda k:k[0]==1),pm(rhod,Mof(p)))
def Bos(p): return swp(Aos(swp(p)))
cw=lambda k:2*k[4]+k[5]
if __name__=='__main__':
    print('d',DD,'terms',len(c),'max w1',max(k[0] for k in c),'sym',c==swp(c))
    A_=Aos(c);B_=Bos(c);AB_=Aos(B_); print('AB=BA',AB_==Bos(A_)); g=pa(pa(pa(c,A_,-1),B_,-1),AB_)
    for n in (0,1): print('(1-A)(1-B)c C-weight',n,show(sel(g,lambda k:cw(k)==n)) or 0)
    c00=sel(c,lambda k:cw(k)==0); print('c00 cw0:',show(c00))
    gb=pa(c,B_,-1); s=lambda k:2*k[0]+k[1]+cw(k)
    for n in (0,1,2): print('(1-B)c soft D weight',n,show(sel(gb,lambda k:s(k)==n)) or 0)
