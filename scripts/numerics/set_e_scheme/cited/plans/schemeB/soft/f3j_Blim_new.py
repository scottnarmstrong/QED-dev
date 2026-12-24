"""f3j_Blim.py with the new self-energy shape s_d=(d+2)x-4 (SETE-MARGINS-D section 2) in every A operation."""
exec(open('QED-he6/plans/schemeB/f3j_B.py').read().split("if __name__=='__main__':")[0].replace('2*DEN*co','2*(d*d+2)*co'))
def c01(p):
    U1=co(p,'u',1); c0,c1=co(U1,'x',0),co(U1,'x',1); assert c0+c1*x==U1; return c0,c1
def AvalN(p,dv,damp,outdamp):
    c0,c1=c01(p); e=2-dv/2
    f=lambda cs,shift: sum(c*mp.gamma(e+shift)/(2+a-2*(e+shift)) for a,c in cs.items())
    m=f({0:2,1:(dv*dv-4)/2},0)+f({1:mp.mpf(4),2:2*(dv-2)-2,3:-(dv-2)},1)
    con=f({1:dv+2,0:-4},0) if damp=='phi' else mp.gamma(e)*((dv+2)*mp.beta(3,1-e)-4*mp.beta(2,1-e))
    o0,o1=outer(c0,dv,outdamp),outer(c1,dv,outdamp); M=((dv+2)*o0+4*o1)/((dv+2)*(dv-1)); kap=(M-o0)/4
    return m*M/2+con*kap
PK=Pl(K); D_=lambda dv:8*(dv-1)*(dv-2)*2
# sanity: old split reproduced by AvalN with old shape? check new split identity on polynomials at random d
vals=[];old=[]
for e in (0.08,0.04,0.02,0.01):
    dv=4-2*e; dm=mp.mpf(dv); G=mp.gamma(1+mp.mpf(e))**2; pc=PCval(PK,dv,'phi',90)
    B=-8*AvalN(N2,dm,'phi','phi')-AvalN(K,dm,'phi','phi')-pc+AvalN(PK,dm,'phi','phi')
    Bo=-8*Aval(M2,N_2,dm,'phi','phi')-Aval(MK,NK,dm,'phi','phi')-pc+Aval(*rowsMN(PK),dm,'phi','phi')
    vals.append(-B/G/8/D_(dm)); old.append(-Bo/G/8/D_(dm))
    print('e',e,' new shape',mp.nstr(vals[-1],10),'  old shape',mp.nstr(old[-1],10),'  mass-only A(K)+8A(f2b) new',mp.nstr(AvalN(K,dm,'phi','phi')+8*AvalN(N2,dm,'phi','phi'),8),flush=True)
for V in (vals,old):
    T=V[:]
    for k in range(1,4): T=[(2**k*b-a)/(2**k-1) for a,b in zip(T,T[1:])]
    print(' extrapolated',mp.nstr(T[0],9))
