import sys; sys.path.insert(0,'src'); from greedy import *; import collections
q=65519; rk,at,M=load('w/all31.cm'); ix={}
for l in open('w/B.ix'): x=l.split(); ix[int(x[0])]=x
no=dict(l.split() for l in open('w/F.d.no')); pw={}
for l in open('w/pw.ix'): x=l.split(); pw[x[0]]=x
for a,b in no.items(): ix[int(a)]=pw[b]
rh={}
for f in ('w/rh.B','w/rh.F'):
    for l in open(f): x=l.split(); rh[int(x[0])]=tuple(map(int,x[1:]))
F3=[int(l) for l in open('w/basF4')]; o3={}
for l in open('log/solve.PF'):
    t=l.split()
    if t[0]=='x' and t[1]=='1': o3[F3[int(t[2])-1]]=int(t[3])
print('set 3 coefficients: nonzero at d=4',sum(v==0 for v in o3.values()),'zero there',sum(v>0 for v in o3.values()))
first=sorted(F3,key=lambda p:(o3[p]>0,rh[p][2])); a=greedy(M,at,first,q,rk); print('of the 123 independent',len(a),'; of the nonzero ones',sum(o3[p]==0 for p in a),'of',sum(v==0 for v in o3.values()))
kind={'0':0,'C':1,'B':2,'Q':2,'A':3}
sp=lambda p:sum(max(0,int(y)) for y in ix[p][6].split(','))
W={ 'lines, powers (as now)':lambda p:(int(ix[p][1]),sp(p),kind[ix[p][4]],int(ix[p][5]),p),
    'lines, denominators':lambda p:(int(ix[p][1]),rh[p][4]>0,rh[p][2],sp(p),p),
    'denominators':lambda p:(rh[p][4]>0,rh[p][2],int(ix[p][1]),sp(p),p),
    'denominators and numerators':lambda p:(rh[p][4]>0,rh[p][2]+rh[p][3],int(ix[p][1]),sp(p),p),
    'length of the row x size':lambda p:(rh[p][4]>0,rh[p][0]*(rh[p][2]+rh[p][3]),p),
    'no squares, then denominators':lambda p:(kind[ix[p][4]]>1,rh[p][4]>0,rh[p][2],sp(p),p)}
C=[p for p in ix if p in rh and p in at and p not in o3 and ix[p][4]!='B']
for n,(name,w) in enumerate(W.items()):
    P=greedy(M,at,a+sorted(C,key=w),q,rk); N=P[len(a):]; R=[rh[p] for p in N]; assert P[:len(a)]==a
    print('%-32s new %d kinds %s lines %s powers<=%d mean %.1f | functions per row %.0f, lowest order %d, denominator bits median %d sum %d, largest numerator %d, too large %d'%(name,len(N),dict(collections.Counter(ix[p][4] for p in N)),dict(sorted(collections.Counter(ix[p][1] for p in N).items(),key=lambda t:int(t[0]))),max(map(sp,N)),sum(map(sp,N))/len(N),sum(r[0] for r in R)/len(R),min(r[1] for r in R),sorted(r[2] for r in R)[len(R)//2],sum(r[2] for r in R),max(r[3] for r in R),sum(r[4]>0 for r in R)))
    open('w/ch%d'%n,'w').writelines('%d\n'%p for p in P)
