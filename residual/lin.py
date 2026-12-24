from fac import *
for dv in (4,987654321):
    f=Fam('j',dv); A=els(f)['A']; al=f.eng([0]*9,1)[3]; rows=[]
    for m in (1,2,3,4,5):
        mu=[1]*9; mu[5]=m; v,_,_=raw(f,(A,),[0]*9,1,2,mu); a2,a5=al[2],al[5]*m%PP; U=(a2+a5)%PP; x=a5*iv(U)%PP
        rows.append((x,v[1][0]*pow(U,3,PP)%PP))
    # fit cubic in x and report degree
    import itertools
    xs=[r[0] for r in rows]; ys=[r[1] for r in rows]
    M=[[pow(x_,k,PP) for k in range(5)]+[y] for x_,y in zip(xs,ys)]
    from softC import lsolve
    s,ok,_=lsolve(M); print('d',dv,'coefficients of x^0..x^4 (times U^3):',[s.get(k,0)!=0 for k in range(5)])
