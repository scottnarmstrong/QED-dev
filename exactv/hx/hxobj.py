"""f3h objects of hs.py, built exactly in Q(d) (d symbolic). Same construction as hs.py/hd0.py/rb2.py; only the number field changes (mod p at fixed d -> Q(d))."""
import sys,os,fractions,pickle,time
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from qd import Q as QQ,D as DSYM
from flint import fmpq_poly
_F=fractions.Fraction; fractions.Fraction=QQ
import rb2; fractions.Fraction=_F
rb2.DIM=DSYM
src=open(H+'/rb2.py').read()
assert "c=c-PP if c>PP//2 else c; " in src
exec(compile(src[src.index("def inner("):src.index("def show(")].replace("c=c-PP if c>PP//2 else c; ",""),'rb2x','exec'),rb2.__dict__)
from rb2 import *
from data import setE,merged
from fan import geom
F=setE('h'); V,m2=geom(F); MF=merged(F); nu=[max(0,max(l[i] for l in MF)) for i in range(9)]
cv=lambda cc:QQ(fmpq_poly([int(z) for z in cc]))
TT=[([nu[i]-l[i] for i in range(9)],cv(c)*(F['sign']**(sum(l)%2))) for l,c in MF.items() if any(c)]
memo.clear(); t0=time.time(); c=inner(V,m2,TT,None); print('f3h inner object: terms',len(c),round(time.time()-t0,1),'s',flush=True)
h=QQ(1,2); d_=DSYM
rhod=pm(pa(ps(X1,2),mono(x1=2),-1),pa(ONE,ps(X1,(d_-2)*h)))
fc=(d_*d_-4)*h*h
class _M: pass
hd0=_M(); 
for k,v in dict(Q=QQ,DD=None,PP=None,D3=D3,X1=X1,W1=W1,ONE=ONE,mono=mono,pa=pa,pm=pm,ps=ps,c=c,memo=memo,inner=inner,h=h,d_=d_,fc=fc,rhod=rhod).items(): setattr(hd0,k,v)
sys.modules['hd0']=hd0
hsrc=open(H+'/hs.py').read()
a=hsrc.index("from objs import *"); b=hsrc.index("import ser; from ser import")
body=hsrc[a:b].replace("v=sum(z*pow(DD,i,PP) for i,z in enumerate(cc))*(-1)**(sum(l)%2)%PP","v=cv(cc)*(-1)**(sum(l)%2)").replace("inner([[v[0],v[1],0,-v[3]] if i in us else [0]*4 for i,v in enumerate(V)],m2,T,PP)","inner([[v[0],v[1],0,-v[3]] if i in us else [0]*4 for i,v in enumerate(V)],m2,T,None)")
g=dict(globals()); g['INS']=os.environ.get('INS','true'); g['MODE']='all'
exec(compile("from hd0 import Q,D3,X1,W1,ONE,mono,pa,pm,ps,c,memo,inner,h,d_,fc,rhod\n"+body.replace("INS=os.environ.get('INS','true')\n",""),'hsx','exec'),g)
T=g['T']; print('objects built; block identity M + cG = 2I and AB=BA asserted exactly in Q(d) (INS=true)',round(time.time()-t0,1),'s')
cl=lambda q:[str(z) for z in q.coeffs()]
def tonum(o): return {m:{k:(cl(v.n),cl(v.m)) for k,v in p.items()} for m,p in o.items()}
out={k:[(tonum(o),cl(QQ(s).n),cl(QQ(s).m)) for o,s in v] for k,v in T.items()}
pickle.dump(out,open(H+'/hobj_'+g['INS']+'.pkl','wb')); print({k:[sum(len(p) for p in o.values()) for o,_ in v] for k,v in T.items() if k in('all','bare')})
