"""Gauss-Legendre rules with integer numerators over 2^P, and the error bound which the kernel test
`Rule.test` accepts. Writes no file."""
from flint import arb, ctx, fmpz
def rnd(x): 
    m=(x+arb(0.5)).floor().unique_fmpz(); assert m is not None; return int(m)
def rule(n,P):
    ctx.prec=2*P+80; out=[]
    for k in range((n+1)//2):
        x,w=arb.legendre_p_root(n,k,weight=True)
        if n%2 and k==n//2: out.append((0,rnd(w*arb(2)**(P-1))))
        else: out.append((rnd(x*arb(2)**P),rnd(w*arb(2)**P)))
    return out
def need(pairs,P,N):
    b=2*P; W=sum(w for _,w in pairs); E=abs(W-2**P); st=[[w,x*x,3<<b,2*x*x+(1<<b)] for x,w in pairs]
    assert all(x<=1<<P for x,_ in pairs) and 4*(N+2)**2<=1<<b and W*N*N<=1<<b
    for j in range(N+1):
        if j:
            M=sum(s[0]*s[2] for s in st); c=4*j*j-1; d=abs(M*c+(1<<(P+b))-c*(W<<(b+1))); E=max(E,-(-d//(c<<b)))
        for s in st:
            s[2],s[3]=s[3],((4*s[1]*s[3])>>b)+(8<<b)-(2*s[3]+8*s[1]+s[2])
    return E
