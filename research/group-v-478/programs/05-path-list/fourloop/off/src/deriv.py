"""deriv.py BASIS.ix OUT.d: the basis labels and their derivatives with respect to M at p^2=-1 (ids 500000+i)"""
import sys; sys.path.insert(0,'src'); from offcand import *
def parse(t,L):
    v=[];i=0
    while i<len(t):
        if t[i]=='0': v.append(0); i+=1
        else: v.append(int(t[i:i+2])); i+=2
    assert len(v)==L; return tuple(v)
HS,rec,_=readmap('w/hosts.map'); X={}; o=open(sys.argv[2],'w')
for i,l in enumerate(open(sys.argv[1])):
    t=l.split(); f=int(t[2]); H=HS[f]; X.setdefault(f,Expand(H)); nu=[int(x) for x in t[6].split(',')]; u,v=[parse(x,H.L) for x in t[7].split('.')] if t[4]!='0' else (None,None); n=X[f].num(t[4],u,v)
    X[f].write(o,int(t[0]),f,nu,n)
    for a in range(H.L,H.n0):
        if nu[a]: m=list(nu); m[a]+=1; X[f].write(o,500000+i,f,m,n,-nu[a])
