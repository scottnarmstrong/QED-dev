"""legt.py SYS ROW Z C R Q P K OUT: as leg.py for the systems in t = 1 - z (row/trial/sys_SYS.json); centre t = C/Q = 1 - Z -> row/trial/leg_OUT.pkl"""
from cfg import *
import sys,json,pickle,time,os; t0=time.time(); a=sys.argv[1:]; SYS,ROW,Z=a[:3]; C,R,Q,P,K=map(int,a[3:8]); OUT=a[8]; V=os.getcwd(); R0=((os.getenv('QED_WORK') or os.getcwd()) + '/plans/ivm/')
from fractions import Fraction as Fr; from flint import arb,ctx,fmpq,fmpq_poly; ctx.prec=460; sys.set_int_max_str_digits(0); sys.path[:0]=[R0+'rowc/d3',R0+'rowleg']; os.chdir(R0+'rowc'); import legtext as lt, rowleg as rl; os.chdir(V); rl.OFF=1
S=json.load(open('row/trial/sys_%s.json'%SYS)); N=S['N']; ix=S['ix']
for c in S['cols']: c['e']=[[int(x) for x in p] for p in c['e']]; c['ent']=[[i,[[int(x) for x in p] for p in ps]] for i,ps in c['ent']]
y=pickle.load(open('row/adj_%s_%s.pkl'%(ROW,SYS),'rb'))[float(Z)]; assert len(y)==N; y=[arb(x) for x in y]; z=Fr(C,Q); assert abs(1-float(z)-float(Z))<1e-12; za=arb(z.numerator)/z.denominator
if SYS==NA: y[ix.index(TAD)]+=arb(pickle.load(open(os.environ['ROW0'],'rb'))['v'])
for p,al in S['hist']:
    for i,cs in al.items():
        v=arb(0)
        for c in reversed(cs): f=Fr(c); v=v*za+arb(f.numerator)/f.denominator
        y[p]=y[p]+v*y[int(i)]
for i in S.get('scale',[]): y[i]=y[i]/za
ev=lambda l: sum((c*z**k for k,c in enumerate(l)),Fr(0)); w=[]; big=0
for i in range(N):
    e=ev(S['cols'][i]['e'][0]); m=y[i]*e.denominator/e.numerator; big=max(big,abs(float(m))); w.append(int((m*arb(2)**P+arb(0.5)).floor().unique_fmpz()))
print('functions',N,'nonzero',sum(x!=0 for x in w),'largest y %.2e'%max(abs(float(x)) for x in y),'largest multiplier %.2e'%big,'%.0f s'%(time.time()-t0),flush=True)
# the recurrence runs with PP bits; it is unstable in one direction for each inner singular point inside the circle: remove these directions with NM trial solutions, so that the coefficients at the end vanish
PP=int(os.environ.get('PP','720')); NM=int(os.environ.get('NM','3')); KB=K+40; order=lt.blocks(S); import random; random.seed(5)
def run(w): B=dict(C=C,R=R,Q=Q,P=PP,s0=0,a0=0,u=[[[[x]]] for x in w]); un,bl,gi,irr,inf=lt.compute(S,B,False,lambda i,t:1,1,KM=KB,order=order); assert not irr; return [x[0][0]+[0]*(KB+1-len(x[0][0])) for x in un],bl,gi,inf
ctx.prec=2600; y=[v.mid() for v in y]; w=[]
for i in range(N): e=ev(S['cols'][i]['e'][0]); w.append(int((y[i]*e.denominator/e.numerator*arb(2)**PP+arb(0.5)).floor().unique_fmpz()))
from concurrent.futures import ProcessPoolExecutor
tr=[[random.randrange(-2**40,2**40)<<(PP-200) for _ in range(N)] for _ in range(NM)]
import multiprocessing as mpc
with ProcessPoolExecutor(NM+1,mp_context=mpc.get_context('fork')) as ex: rs=list(ex.map(run,[w]+tr))
U0,bl,gi,inf=rs[0]; Us=[r[0] for r in rs[1:]]; print('recurrence %.0f s'%(time.time()-t0),'last coefficient 2^%d of 2^%d'%(max(abs(x[KB]) for x in U0).bit_length()-PP,0),flush=True)
from flint import arb_mat
ctx.prec=2600
if NM:
    win=range(KB-12,KB+1); s_=arb(2)**(-PP); M=[[arb(u[i][n])*s_*arb(2)**(n-KB) for u in Us]+[arb(U0[i][n])*s_*arb(2)**(n-KB)] for i in range(N) for n in win]; G_=arb_mat(NM,NM,[sum((r[a]*r[b] for r in M),arb(0)) for a in range(NM) for b in range(NM)]); g_=arb_mat(NM,1,[-sum((r[a]*r[NM] for r in M),arb(0)) for a in range(NM)]); dl=G_.solve(g_); print('correction of the start values, largest %.1e'%max(abs(float(dl[a,0]*tr[a][i]*s_)) for a in range(NM) for i in range(N)))
else: dl={}
un=[]
for i in range(N):
    l=[int(((arb(U0[i][n])+sum((dl[a,0]*Us[a][i][n] for a in range(NM)),arb(0)))*arb(2)**(P-PP)+arb(0.5)).floor().mid().unique_fmpz()) for n in range(KB+1)]
    cut=l[K+1:]; l=l[:K+1]
    while l and l[-1]==0: l.pop()
    un.append([[l]])
ctx.prec=460; print('coefficients: size at order 0, 50, 100, 150, 200, K',['2^%d'%(max(abs(u[0][0][n]) if n<len(u[0][0]) else 0 for u in un).bit_length()-P) for n in (0,50,100,150,200,K)],'digits together',sum(len(str(abs(c))) for x in un for c in x[0][0]),'%.0f s'%(time.time()-t0),flush=True); B=dict(C=C,R=R,Q=Q,P=P,s0=0,a0=0,u=un)
es,n,err=rl.block_check(S,B); print('residual: bits',es,'coefficients',n,'error of the residual for each component %.1e, times the length %.1e'%(float(err),float(err)*2*R/Q),'%.0f s'%(time.time()-t0),flush=True)
B['es']=es; pickle.dump(dict(blocks=[B],PT=None,sub=SYS,kind='finite'),open('row/trial/leg_%s.pkl'%OUT,'wb'))
