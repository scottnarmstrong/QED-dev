"""mkf.py : from fourloop/basis/set1x.d: f_all.d (one target: sum of all functions with weights, for the optimizer) and t/N.t (file N+1 = function N times 8, whole numbers, labels as in tgte.py) ; labels in vanishing sectors are reported"""
import os,random
from fractions import Fraction as Q
P=2**61-1; random.seed(478); os.makedirs('t',exist_ok=True)
t=open(((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/target/w/ball.map')).read().split(); NF,L,N,n0=map(int,t[:4]); i=4+NF*(N*N+n0); S=set()
while i<len(t): S.add((int(t[i]),int(t[i+1]))); i+=5+(int(t[i+4])+1)*L*(L+1)
F={}; o=open('f_all.d','w'); drop=0
for l in open(((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/fourloop/basis/set1x.d')):
    w=l.split()
    if not w: continue
    assert w[16:19]==['1','0','0']; F.setdefault(int(w[0]),[]).append((int(w[1]),tuple(map(int,w[2:16])),Q(w[19])))
for n in sorted(F):
    g=random.randrange(2,P); q={}
    for f,e,c in F[n]:
        print(1,f,*e,1,0,0,c.numerator*pow(c.denominator,-1,P)*g%P,file=o)
        if (f,sum(1<<a for a in range(n0) if e[a]>0)) not in S: drop+=1; continue
        k=0
        for x in e: k=k<<4|(x+6)
        assert (8*c).denominator==1; q[f<<56|k]=q.get(f<<56|k,0)+int(8*c)
    with open('t/%d.t'%(n+1),'w') as h:
        for a,b in q.items():
            if b: print(a,b,0,0,0,0,0,0,file=h)
H={}
def small(x):
    x%=P
    for j in range(4):
        z=x*2**j%P; z=z-P if z>P//2 else z
        if abs(z)<10**6: return Q(z,2**j)
    raise SystemExit('no small number')
from math import comb
for l in open(((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/target/w/h3.d')):
    w=l.split(); f=int(w[1]); e=tuple(map(int,w[2:16])); H.setdefault(int(w[0]),[]).append((f,e,[(int(w[17+3*j]),int(w[18+3*j]),small(int(w[19+3*j]))) for j in range(int(w[16]))]))
hd=0
for n in sorted(H):
    g=random.randrange(2,P); q={}
    for f,e,c in H[n]:
        assert all(u==0 for a,u,x in c); print(1,f,*e,len(c),*[y for a,u,x in c for y in (a,0,x.numerator*pow(x.denominator,-1,P)*g%P)],file=o)
        if (f,sum(1<<a for a in range(n0) if e[a]>0)) not in S: hd+=1; continue
        k=0
        for x in e: k=k<<4|(x+6)
        z=q.setdefault(f<<56|k,[0]*7)
        for a,u,x in c:
            for b in range(a+1): v=x*comb(a,b)*4**(a-b)*8; assert v.denominator==1; z[b]+=int(v)
    with open('t/%d.t'%(n+800),'w') as h:
        for a,b in q.items():
            if any(b): print(a,*b,file=h)
o.close(); print('rows from sectors of the hidden relations',len(H),'as targets 1001..',max(H)+800,'labels in vanishing sectors',hd)
print('functions',len(F),'lines',sum(map(len,F.values())),'labels in vanishing sectors',drop,'numbers 1..283',sorted(F)==list(range(1,284)))
