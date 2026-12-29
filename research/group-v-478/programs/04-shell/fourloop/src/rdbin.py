"""read the output of qred/pred: masters [(sector,key)], rows {target:{master:(v,r,u)}}"""
from array import array
def rd(fn):
    a=array('q'); f=open(fn,'rb').read(); a.frombytes(f); nm,nt,w=a[0],a[1],a[2]; p=3; ms=[(a[p+2*i],a[p+2*i+1]) for i in range(nm)]; p+=2*nm; R={}; M=2**64-1
    for _ in range(nt):
        i,n=a[p],a[p+1]; p+=2; r={}
        for k in range(n): j,v,d=a[p:p+3]; r[j]=(v,d,sum((a[p+3+i]&M)<<64*i for i in range(w))); p+=3+w
        R[i]=r
    return ms,R
