"""f3b: the letters from bNum by truncated substitution (only the monomials that can contribute), checked against the full bBlk; E[D3 D4 D5] against f3g"""
import io,contextlib,sys
with contextlib.redirect_stdout(io.StringIO()): from ident_b import *
from cost_b import *; from degd_f import fromP
E=lambda *i:tuple(sum(j==k for j in i) for k in range(10)); z_,w_,p_,q_,y_,u_,x_=range(7)
sh=[{E(q_):1,E(y_,z_):-1},{E(z_):1},{E(x_):1,E(x_,z_):-1},{E(p_):1,E(y_,y_,w_):1},{E(y_,w_):-1},{E(y_,x_,w_):1},{E(w_):1},{E(x_,w_):-1},{E(u_):1,E(x_,x_,w_):1}]
pk=lambda P:{tuple(map(int,e[:7]))+(0,0,int(e[7])):int(c.p) for e,c in P.to_dict().items()}
def best(n0): return min(((lambda t:(t[1],v,t[0]))(st(lambda:subst(n0,sh,v))) for v in [random.sample(range(9),9) for _ in range(12)]),key=lambda t:t[0])
n0=fromP(N); d0=fromP(DEL); deg=lambda m,ix:sum(m[i] for i in ix)
def go(nm,src,flt,post,ref):
    L={m:v for m,v in src.items() if flt(m)}; s,v,r=best(L); r={m:c for m,c in r.items() if post(m)}; print('%-26s monomials used (with d) %6d  steps %7d  terms kept %6d  equals the part of bBlk: %s'%(nm,len(L),s,len(r),r==pk(ref)),flush=True)
b=Blk(N); bD=Blk(DEL)
go('A: u^1 of bBlk bNum',n0,lambda m:m[8]==1,lambda m:m[5]==1,opA(b))
go('P: weight 5',n0,lambda m:deg(m,(6,7,8))==5,lambda m:True,Blk(opP(N)))
go('B: p^3',n0,lambda m:m[3]>=3,lambda m:m[2]==3,opB(b))
row=lambda P:part(P,(0,),1).context().from_dict({e:c for e,c in P.to_dict().items() if e[0]==1 and e[1]==0})
go('E: z^1 w^0',n0,lambda m:deg(m,(4,5,6,7))==0 and m[1]<=1,lambda m:m[0]==1 and m[1]==0,row(b))
go('E of bDel: z^1 w^0',d0,lambda m:deg(m,(4,5,6,7))==0 and m[1]<=1,lambda m:m[0]==1 and m[1]==0,row(bD))
go('B of bDel: p^3',d0,lambda m:m[3]>=3,lambda m:m[2]==3,opB(bD))
dr=S_.from_dict({e:c for e,c in b.to_dict().items() if e[0]==1 and e[3]==2 and not(e[1] or e[2] or e[4])}); go('D: z q^2',n0,lambda m:deg(m,(3,4,5,6,7))==0 and m[1]<=1,lambda m:m[0]==1 and m[3]==2 and not(m[1] or m[2] or m[4]),dr)
print('row of D =',dr.factor() if len(dr)<200 else len(dr)); print('max exponents of bBlk bNum',[max(int(e[i]) for e in b.to_dict()) for i in range(8)],'| of the data basis: see T')
import lnum,lnum_i
def setl(L,ex):
    lnum.LS[:]=[sum((l[j]*X[j] for j in range(3)),zero) for l in L]; lnum.LC[:]=[[sum((l[k]*X[C3[j][k]] for k in range(3)),zero) for j in range(3)] for l in L]
    lnum.MUL[:]=[d*sum((l[j]*lnum.LC[i][j] for j in range(3)),zero)-lnum.LS[i]**2+2*ex[i]*lnum.LS[i] for i,l in enumerate(L)]
    lnum.DER[:]=[[2*lnum.LC[i][j]*(ex[i]-lnum.LS[i]) for j in range(3)]+[-2*lnum.LC[i][a]*lnum.LC[i][b] for a,b in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))] for i in range(9)]; lnum.MEMO.clear(); lnum.MEMO[(0,)*9]=one
setl(lnum.fgLine,lnum.fgExt); print('E[D3 D4 D6] of f3g = E[D3 D4 D5] of f3b as Lean polynomials:',lnum.gOpPow((0,0,0,1,1,0,1,0,0))==E345)
bx=[max(k for m in J['terms'][0]['num'] for i,k in m[1] if J['atomnames'][i]=='t%d'%j) for j in range(9)]; print('max exponents of data term 1',bx)
