"""The left side of the certificate: tree of labels and vanishing labels for `checkT` (file Target.lean), and Value.lean."""
import paths
from math import comb
import link as K
from exist import sectors,li
NU={'h':(1,1,1,4,2,2,0,0,0)}
def tree(ks):
    if len(ks)==1:return f'.lf {ks[0]} 0 0'
    m=len(ks)//2;return f'.nd {ks[m-1]} ({tree(ks[:m])}) ({tree(ks[m:])})'
def expand(f,q):
    """labels of the density with the massive photon q, {(label, degree in d, degree in T): coefficient}, in table signs"""
    mom,ms,Tg,comp=paths.families()[f];nu=NU[f];o={}
    for n,c in [(tuple(n),c) for n,c in list(Tg.items())+[(tuple(a),b) for a,b in comp['completion']]]:
        k=nu[q]-n[q]
        for j in range(k+1):
            m=list(n);m[q]=nu[q]-j
            for e,x in enumerate(c):
                key=(tuple(m),e,k-j);o[key]=o.get(key,0)+comb(k,j)*int(x)
    return o
def data(f,q,k,C):
    o=expand(f,q);labs=sorted({a[0] for a in o});S=sectors()[k];N=S[0]
    tg={(tuple(n),x,y):c for n,p in C.tg for x,y,z,c in p};nz=lambda d:{a:c for a,c in d.items() if c}
    van={};rest=[]
    for n in labs:
        z=next((z for z in C.zs if all(n[h]<=0 for h in range(9) if z>>(4*h+3)&1)),None)
        if z is None:rest.append(n)
        else:van.setdefault(z,[]).append(n)
    vs={n for l in van.values() for n in l};assert nz({a:c for a,c in o.items() if a[0] not in vs})==nz(tg),'the target of the certificate is not the table'
    pk=lambda n:k*16**9+sum((x+6)<<4*i for i,x in enumerate(n))
    deg=max(a[1] for a in o);nrm=sum(abs(c) for c in o.values())
    print('labels',len(labs),'vanishing',len(vs),'in',len(van),'sectors; degree',deg,'norm',nrm)
    return sorted(map(pk,labs)),[(K.zer(S,z),list(map(pk,l))) for z,l in van.items()],deg,nrm
