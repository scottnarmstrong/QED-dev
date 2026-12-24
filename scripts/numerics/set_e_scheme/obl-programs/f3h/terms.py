"""The complete term list of hSharp as exact polynomials, and structural checks (pairs, one-polynomial forms, agreement with sharp/hs.py mod p)."""
from dterm import *
IAp=part_red(['a0',3,'m',3,'a1',4,'a1',3,'a0'])      # A contracted; here the remaining block is integrated at once: polynomial in D0,D3,w,x
c1=(d-1); c2=(d-2)
GF=64*c1*c2*((d*d-4)*w2*x2-(4*d-8)*w2-(2*d-4)*x2**3+8*x2); GS=-64*c1*c2**2*w2*((d+2)*x2-4)
G={'F':GF,'S':GS}
lab=lambda: D3*((1-x1)**2*D3+mh(w1,x1))
Dh={('K',m):red_(g*lab()) for m,g in G.items()}                              # T_D(1-T_B)N
row=TB(O(IA),O(IAB)); rowU=oadd((O(IA),1),(row,-1))                          # insertion object (1-T_B) Delta_A, block-1 mode is a dummy K
def TDrow(o):
    """T_D of (row of A) x o : row = 2 E[D12] + (d-2)/2 (E[K2 D12]-E[D12^2]), weights 1,3,2 ; o: weight >= ?"""
    r={}
    for (m,b),p in o.items():
        if b=='K': p=sum((cut(p,2-n)*(-de2*D3)**n*fmpq(1,[1,1,2][n]) for n in range(3)),zero); b='F'
        w0,w1_=cut(p,0),cut(p,1)-cut(p,0)
        assert w0==zero,'weight 0'
        r=oadd((r,1),({('F',b):red_(2*mh(w1,x1)*w1_)},1))
    return r
if __name__=='__main__':
    r=TDB(); D=oadd((r['N'],1),(r['B'],-1)); print('T_D(1-T_B)N = G lab:',oadd((D,1),(Dh,-1))=={})
    X=r['B'][('K','F')]; print('X = T_D T_B^os N:',X.factor())
    print('T_D N - X = G_F lab:',r['N'][('K','F')]-X==Dh[('K','F')], ' T_D T_B^sharp N = -G_S lab:',r['B'][('K','S')]==-Dh[('K','S')])
    print('soft row of A = Delta density: ',4*mh(w1,x1)+ (d-2)*0*one!=zero, ' f w+rho = 2E[D12]-+(d-2)/2 (E[K D12]-E[D12^2]) at D3=0:',
        [ (2*E1(B)+s*c2*h*(E1(A*B)-E1(B*B))).compose(*[ctx.gen(i) for i in range(5)],D0,zero,A,B,C,ctx=ctx)==H1 for s in (1,-1)])
    try:
        ro=TDrow(rowU); rb=TDrow(row); print('T_D row: {D,A}-{D,A,B}:',{m:p==G[m[1]]*mh(w1,x1)*D3 for m,p in ro.items()},' {D,A,B} alone',{m:str(p.factor())[:200] for m,p in rb.items()})
        rn=TDrow(O(IA)); print(' {D,A} alone',{m:str(p.factor())[:200] for m,p in rn.items()})
    except AssertionError as e: print('row',e,cut(IA,0).factor(),{m:str(cut(p,0)) for m,p in rowU.items()})
    DA={('F',m):red_(g*mh(w1,x1)*D3) for m,g in G.items()}
    print('pair {D,A} - {D,C,A} = 0:',oadd((TC(DA),1),(DA,-1))=={})
    CD=TC(Dh); print('T_C T_D:',{m:str(p.factor()) for m,p in CD.items()})
    # hs.py's order: full T_A after T_D
    DI={('K',m):red_(g*D3*fmpq(1,4)) for m,g in G.items()}; DAh=TA(Dh,DI); print('A after D (hs.py order): T_A(D)-T_C T_A(D) = 0:',oadd((TC(DAh),1),({m:red_(p) for m,p in DAh.items()},-1))=={})
    # factors
    from functools import reduce
    for n,p in (('N',N),('IA',IA),('IAB',IAB)):
        q,rr=divmod(p,c2); cs=[abs(int(c)) for _,c in q.terms()]; import math; print(n,'divisible by d-2',rr==0,'content',reduce(math.gcd,cs),'by d-1',divmod(q,c1)[1]==0)
