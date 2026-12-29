"""prep.py: the 283 functions of ../../fourloop/basis/set1w.ix in the form of offcand.py (mass M), for set1: w/pref.d, w/pref.d.ix (id 700000+number). The sector of each label must be a representative; the kinds are 0, C, Q"""
import sys; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/pilot3/src')); sys.path.insert(0,'src'); import offcand as O
from numbound import parse
LIST=sys.argv[1] if len(sys.argv)>1 else ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/basis/set1w.ix')
HS,rec,_=O.readmap('w/hosts.map'); reps={(c,d) for a,b,c,d,X in rec}; n=0; bad=[]; E={}; shell=0
with open('w/pref.d','w') as o, open('w/pref.d.ix','w') as fi:
    for l in open(LIST):
        t=l.split(); num,f,m,kind=int(t[0]),int(t[2]),int(t[3]),t[4]
        nu=list(map(int,t[6].split(','))); H=HS[f]
        if len(nu)<H.N: nu+=[0]*(H.N-len(nu))
        if (f,m) not in reps or sum(1<<a for a in range(H.n0) if nu[a]>0)!=m: bad.append(l); continue
        if kind=='0': u=v=None; vs=[]; fac=()
        else: u,v=[tuple(parse(x,H.L)) for x in t[7].split('.')]; vs=[u,v]; fac=(0,1) if kind=='C' else (0,1,0,1)
        R=O.S(H,m,vs); a,b=R.ok(nu,fac,False),R.ok(nu,fac,True); shell+=b
        if not a: bad.append(('diverges',l))
        if f not in E: E[f]=O.Expand(H)
        E[f].write(o,700000+num,f,nu,E[f].num(kind,u,v)); print(700000+num,t[1],f,m,kind,t[5],','.join(map(str,nu)),t[7] if kind!='0' else '1',int(b),file=fi); n+=1
print('labels',n,'problems',len(bad),bad[:3],'converge on the shell',shell)
