"""endclass.py SUB 1|inf OUT p...: exact rows at an end. The class of the adjoint solutions lam (for each p: poles up to p; with no log condition) with lam.F = target.F for every allowed F (z = 1), lam.F = 0 (infinity).
Stored for each p: basis of the homogeneous class and one particular solution (in the coordinates of all adjoint solutions), heads; and the F annihilated by the homogeneous class with the values lam.F. -> OUT"""
from cfg import *
import sys,pickle,time; sys.path[:0]=['src','row']; from blk import *; t0=time.time(); sub,PT,OUT=sys.argv[1:4]; PS=[int(x) for x in sys.argv[4:]]; ix=pickle.load(open('row/clo.pkl','rb'))[0 if sub==NB else 1]; n=len(ix); E=sub_(ix); shell=[L[i][8]=='1' for i in ix]; g=[GR[i] for i in ix]; tad=ix.index(TAD); PT0=PT; from nphead import place; E,pt=place(E,PT); PT=PT.replace('inft','inf')
C=pickle.load(open('w/coefv.pkl','rb')); Kn={int(a):int(c) for a,b,c in (l.split() for l in open('w/link123.txt') if l[0]!='#')}; T=[fmpq(0)]*n
if PT=='1':
    for k,c in C.items():
        if c: T[ix.index(Kn[k])]=fmpq(c.numerator,c.denominator)
if PT0!='1': T[tad]=fmpq(1)
LIM=6; F=Local(E,n,pt); F.exact(4); print('F: exponents',F.ex,'sum',F.total,'%.0f s'%(time.time()-t0),flush=True); A=Local({(j,i):(-a,b) for (i,j),(a,b) in E.items()},n,pt); A.exact(LIM); print('adjoint: exponents',A.ex,'sum',A.total,'%.0f s'%(time.time()-t0),flush=True)
from nphead import heads,S,pairing,kernel
A.select(lambda i,k,l:False,0); HA=heads(A,LIM); al=F.select((lambda i,k,l:k<0 or (k==0 and l>0 and shell[i])) if PT=='1' else (lambda i,k,l:k<g[i]),0 if PT=='1' else max(g)); print('allowed',al,flush=True)
SG=[sg for sg,_,_,_ in F.keep]; KA=[]                                   # allowed F in coordinates of all F
F_all=F.sol; res={}
sel=F.keep; F.keep=[(sg,gg,P,KS) for sg,gg,P,KS in F.sol]; HF=None
F.keep=sel; HS=heads(F,LIM); W={sg:pairing(HA,HS,sg) for sg in SG}; tw={}
for sg in SG:
    w=HS[sg][1]; tw[sg]=[fmpq(0)]*w
    for (i,b),v in HS[sg][0].get((0,0),{}).items():
        if sg==0: tw[sg][b]+=T[i]*v
print('target values not 0:',sum(x!=0 for v in tw.values() for x in v),flush=True); full=A.sol
st=lambda s:[((int(sg.p),int(sg.q)),{m:[S(x) for x in xs] for m,xs in gg.items()},P,KS) for sg,gg,P,KS in s]
out={}; tot=0; vals=[]
for sg,_,PP,_ in A.sol:                                  # no condition on the poles: all solutions, annihilated F = the allowed ones
    ns,part=kernel(W[sg].transpose(),tw[sg]); assert part is not None; out[(int(sg.p),int(sg.q))]=dict(hom=S(ns),part=S(part)); tot+=ns.ncols(); print('class',sg,'of',PP,'homogeneous',ns.ncols(),'%.0f s'%(time.time()-t0),flush=True)
for sg,gg,w,KS in F.keep:
    if w: vals+=[(int(x.p),int(x.q)) for x in tw[sg]]
pickle.dump(dict(keep=[x for x in st(F.keep) if x[2]],vals=vals),open(OUT.replace('.pkl','_ann99.pkl'),'wb'))
pickle.dump(dict(ix=ix,A=st(A.sol),res={99:out}),open(OUT,'wb')); print('homogeneous class',tot,'done %.0f s'%(time.time()-t0))
