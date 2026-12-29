from arr import *
import arr2
def target_value(J,r):
    T=gen5.target(J); val=0
    for e,y in T.items():
        c=sum(a*pow(r.d,m,PR) for m,a in y.items())%PR
        for z,x in enumerate(e): c=c*pow(r.x[z],x,PR)%PR
        val=(val+c)%PR
    return val
def ratio(J,g):      # program / (target * D_g)
    r=Ring(J,range(14)); val=target_value(J,r)*r.x[J.li[g]]%PR; c=cost(J,range(14)); v=c[3].get(0,{}); v=list(v.values())[0] if v else 0; k=v*pow(val,-1,PR)%PR
    return min(k,k-PR,key=abs),c[0]
if __name__=='__main__':
    J=job('ABACBDDC',4)
    for f,name in ((prog,'doubled'),(arr2.prog2,'single')):
        for rv in (0,1):
            for st in (0,1,5,12,17): f(J,4,st,rv); print(name,rv,st,ratio(J,4))
    prog(J,4,5,0); J.li=J.li+[J.li[4]]; ok,a,b,A,B=check(J,[(1,4)]); print(ok,a,b); J.li=J.li[:-1]
    print([k for k in A if k not in B][:2]); print([k for k in B if k not in A][:2])
