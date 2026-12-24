import sys,os; d=sys.argv[1]; sd=int(sys.argv[2]); sys.argv=['hs.py',d,'1']
from hs import *; import hs,inspect,random; sys.path.insert(0,'../t2lean'); import hside
from leanside import G,Ring,pt,pre,inv as ii; import leanside
src=inspect.getsource(orderd); i=src.index('    return [('); ns=hs.__dict__; exec(src[:i].replace('def orderd','def classes')+'    return grp\n',ns); classes=ns['classes']
rg=random.Random(sd); al=[rg.randrange(1,P) for _ in range(6)]; PR=pre(al,[1,1,1,4,2,2]); L=hside.Lean(DD,al); MUT=leanside.MUT
def ref(terms):
    r={}
    for k,v in classes(terms,dict.fromkeys(range(6),0),dict(enumerate(al))).items():
        if v.o==0: r[(k[0]%P,ii(k[1]))]=v.c[0]*PR%P
        else: assert v.o>0
    return r
def coll(*t):
    g={}
    for s,L_ in t:
        for v,E,U in L_: g[E,U]=(g.get((E,U),0)+s*v)%P
    return {k:v for k,v in g.items() if v}
res=[]
def cmp_(n,a,b,must=True):
    ok=a==b; res.append(ok or not must); print('  %-34s classes scan %d Lean %d'%(n,len(a),len(b)),'EQUAL' if ok else 'DIFFERENT in %d'%sum(a.get(k,0)!=b.get(k,0) for k in set(a)|set(b)),'' if must else '(information)',flush=True)
print('f3h d',DD,'seed',sd,'MUT',MUT or '-')
# bare: trace table of objs.numer, own Stein engine -- independent of hs.py and of the Lean labels
V,m2=geo('h'); V=[[-z for z in v] if v[3]==-1 else list(v) for v in V]; N=numer('p',tokens('h'),V,m2); a9=al+[0]*3; Lv=[v[:3] for v in V]; ex=[-v[3] for v in V]
assert all(m==v[3]**2 for m,v in zip(m2,V)) , (V,m2)
S,C,U,F_=pt(Lv,ex,a9); S=S; g=G('h',Lv,ex,None,DD); nu=[1,1,1,4,2,2,0,0,0]
tr={(F_,U):PR*ii(U*U)%P*g.mean(Ring(1),[[z] for z in S],[[z%P] for z in C],nu,[(l,c) for l,c in N])[0]%P}
B=coll((1,L.bare())); cmp_('bare: trace table / fhBare',tr,B); cmp_('bare: trace table / fhTermUv .one',tr,coll((1,L.termUv('1')))); cmp_('bare: hs / fhBare',ref([(O(c8),1)]),B)
A_=TA(O(c8),O(I1)); uv={s:L.termUv(s) for s in ('1','A','B','AB')}; cc={s:L.termC(s) for s in uv}; sg={'1':1,'A':-1,'B':-1,'AB':1}
for n,o in (('A',A_),('B',Bc),('AB',AB_)): cmp_('T_'+n,ref([(o,1)]),coll((1,uv[n])))
cmp_('UV sum',ref([(UV,1)]),coll(*[(sg[s],uv[s]) for s in uv])); cmp_('C2 = T_C(UV) sum',ref([(C2,1)]),coll(*[(sg[s],cc[s]) for s in uv]))
for n,o in (('1',O(c8)),('A',A_),('B',Bc),('AB',AB_)): cmp_('T_C T_'+n,ref([(TC(o),1)]),coll((1,cc[n])))
D,CD_,AD,CAD=L.termD(),L.termCD(),L.termAD(),L.termCAD()
cmp_('D letter',ref([(Dl,1)]),coll((1,D))); cmp_('T_C(D letter)',ref([(TC(Dl),1)]),coll((1,CD_)))
cmp_('hs T_A T_D / Lean T_D T_A',ref([(DA,1)]),coll((1,AD)),False); cmp_('AD = CAD',coll((1,AD)),coll((1,CAD)))
soft=[(-1,D),(1,CD_),(1,AD),(-1,CAD)]
if MUT=='noCAD': soft=soft[:3]
if MUT=='swapAD':
    # T_A(T_D N) taken from hs, C-term left as in Lean
    k=[(v,E,U) for (E,U),v in ref([(DA,1)]).items()]; soft[2]=(1,k)
cmp_('-Dt+CD / fhSoft',ref([(Dt,-1),(CD,1)]),coll(*soft))
sw=[(-1,L.swapped(L.termD)),(1,L.swapped(L.termCD)),(1,L.swapped(L.termAD)),(-1,L.swapped(L.termCAD))]
cmp_('mirror -Et+CE / fhSoft(swap)',ref([(Et,-1),(CE,1)]),coll(*sw))
bare=[(1,L.bare())]; full=bare+[(sg[s],uv[s]) for s in ('A','B','AB')]+[(-sg[s],cc[s]) for s in uv]+soft+sw
cmp_('FULL T[all] / fhSharp',ref(T['all']),coll(*full)); red_=bare+[(sg[s],uv[s]) for s in ('A','B','AB')]+[(-sg[s],cc[s]) for s in uv]+soft[:2]+sw[:2]
cmp_('row coefficient H = G (T_D of the A row)',{(m,k):v.v for m,p in HH.items() for k,v in p.items()},{(m,k):v.v for m,p in GG.items() for k,v in p.items()})
if not MUT: cmp_('FULL, the 12 remaining terms',ref(T['all']),coll(*red_))
print('f3h d',DD,'seed',sd,'MUT',MUT or '-','RESULT','ALL EQUAL' if all(res) else 'MISMATCH')
