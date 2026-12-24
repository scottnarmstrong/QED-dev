"""T_D by rule H3-0, forest by forest, from the label tables: integrate the hard block 2 only, expand e^{-delta2 D3}, go to the canonical basis
(K1=D0, K2=A, D1=D3, D12=B, D2), keep lifted weight 2K+D <= 2, then the exact block-1 mean. Soft row of A: H1 = 2 E[D12] + (d-2)/2 (E[K2 D12]-E[D12^2]) at D3=0."""
from forest import *
kb=lambda p: p
# --- level where block 2 is integrated at fixed k1,l: polynomial in D0,D3,A,B,C (gens) and w2,x2
def part_density(labels,nu=(1,1,1,4,2,2)):
    g={}
    for t,c in labels:
        n=[nu[i]-t[i] for i in range(6)]+[-t[i] for i in range(6,9)]
        key=(n[2],n[5],n[7],n[8]); g[key]=g.get(key,zero)+cf(c)*(-1)**(sum(t)%2)*D0**n[0]*D3**n[3]*A**n[1]*B**n[4]*C**n[6]
    S=Block(w2,x2,g2); r=zero
    for (a,b,c,e),q in g.items(): r+=q*S.M(a,(b,c,e))
    return r
def part_red(tk):      # reduced word with photon 1 only: numerator polynomial before the block-1 mean
    keep={0:([1,0,0,0],0),3:([1,0,0,1],1),1:([0,1,0,0],0),4:([1,1,0,1],1)}; nu=[1,1,0,4,2,0,0,0,0]
    V,m2,Nn=toks(tk,keep,(0,1)); t=zero
    for l,c in Nn:
        s=cf(c)*(-1)**(sum(l)%2)
        for i in range(9):
            n=nu[i]-l[i]
            if n: s*=sq(V[i],m2[i])**n
        t+=s
    return t
def E1(p):             # block-1 mean, w1,x1
    r=zero; M=E1.S
    for e,c in p.terms(): e=tuple(map(int,e)); r+=ctx.from_dict({e[:7]+(0,0,0):c})*M.M(e[7],(e[8],e[9]))
    return r
E1.S=Block(w1,x1,g1)
D2=C                   # after canon(): the generator C stands for D_{k2}=A+B-C-D3+D0
canon=lambda p: p.compose(*[ctx.gen(i) for i in range(9)],D0+A+B-D3-D2,ctx=ctx)
back=lambda p: p.compose(*[ctx.gen(i) for i in range(9)],D0+A+B-D3-C,ctx=ctx)
wD=lambda e:2*e[5]+2*e[7]+e[6]+e[8]+e[9]
def TDpart(p,K2mode,row=None,J=2):
    """p: polynomial in canonical soft variables, w2,x2. returns kept part (still canonical) by powers of delta2 eliminated through y2(1-y2)"""
    p=canon(p); q=zero; m=one; f=fmpq(1)
    # delta2 = x2(1-x2)/w2 is not polynomial: keep it as a separate list
    out=[]
    for n in range(J+1):
        out.append(cut(p,J-n,wD)*m*f); m*=-D3; f/=(n+1)
        if not K2mode: break
    return out          # coefficient of delta2^n
def join(l):            # sum_n delta2^n l[n], after the block-1 mean; gens B=delta2
    r=zero
    for n,p in enumerate(l): r+=E1(back(p))*de2**n
    return r
Np=part_density(target())+part_density(completion()); assert E1(Np)==N
IBp=part_red(['a0',3,'a1',4,'a1',3,'m',3,'a0']); assert E1(IBp)==swp(IB)*0+load('D_A2').compose(ctx.gen(0),w1,x1,w1,x1,*[ctx.gen(i) for i in range(5,10)],ctx=ctx)
# T_B on the partially integrated level, block 2 = (w2,x2)
L2=co(Np,3,1); assert co(Np,3,2)==zero
TBp={'S':w2*(L2-F2*IBp),'F':H2*IBp}
def show_can(l): return {n:str(p) for n,p in enumerate(l) if p!=zero}
def TDB():
    r={}
    r['N']={('K','F'):join(TDpart(Np,True))}
    r['B']={('K',m):join(TDpart(p,False)) for m,p in TBp.items()}
    return {k:{m:redp for m,p in o.items() if (redp:=red_(p))!=zero} for k,o in r.items()}
def lead_dbl(l):
    return {n:{w:len(cut(p,w,wD))-len(cut(p,w-1,wD)) for w in range(3)} for n,p in enumerate(l)}
if __name__=='__main__':
    print('T_D N kept weights by delta2 power',lead_dbl(TDpart(Np,True)),' T_D T_B N',{m:lead_dbl(TDpart(p,False)) for m,p in TBp.items()})
    r=TDB(); D=oadd((r['N'],1),(r['B'],-1)); print({k:{m:len(p) for m,p in o.items()} for k,o in r.items()},{m:len(p) for m,p in D.items()})
    lab=lambda g: g*D3*((1-x1)**2*D3+mh(w1,x1))
    for m,p in D.items():
        G=co(co(co(co(p,6,2),1,0),2,0),7,0); print(m,'G =',G.factor(),'| pure label form:',red_(lab(G))==p)
    for m,p in r['N'].items(): print('T_D N',m,str(p.factor())[:600])
    for m,p in r['B'].items(): print('T_D T_B N',m,str(p.factor())[:600])
