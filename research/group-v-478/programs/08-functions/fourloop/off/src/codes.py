"""codes.py: relation number in w/n7.poly -> code and seed (w/codes.txt). Same order in both lists; in the four sectors where rows were dropped the rows themselves are compared"""
import sys,collections; sys.path.insert(0,'src'); from rawrows import *
sk={}; name={}; SUM={}
for l in open('w/n7.lab'): a=l.split(); s=a[2].split(':'); i=int(a[0]); sk[i]=(int(a[1]),int(s[0])<<12|int(s[1])); name[i]=(int(s[0]),tuple(map(int,a[-14:]))); SUM[i]=sum(name[i][1])
U=collections.defaultdict(list)
for l in open('w/d1.U'): a=l.split(); U[int(a[1])].append((a[2],int(a[3])))
for v in U.values(): v.sort(key=lambda q:(int(q[0],16),q[1]))
f=open('w/n7.poly'); nl,ne,nr=map(int,f.readline().split()); by=collections.defaultdict(list)
for i in range(ne):
    t=f.readline().split(); p=1; r={}
    for _ in range(int(t[0])):
        m,q=int(t[p]),int(t[p+1]); p+=2; r[m]=[tuple(map(int,t[p+4*k:p+4*k+4])) for k in range(q)]; p+=4*q
    by[max(sk[m] for m in r)[1]].append((i,r))
pt=(Fr(7,3),Fr(5,11)) # e,z
def val(r): # poly row at the point: h=e/2, M=1/z, label factor z^SUM
    return {name[m]:v for m,v in ((m,sum(Fr(x,y)*(pt[0]/2)**a*pt[1]**(SUM[m]-b) for a,b,x,y in T)) for m,T in r.items()) if v}
o=open('w/codes.txt','w'); n=0
for s,L in by.items():
    if len(L)==len(U[s]):
        for (i,_),(h,g) in zip(L,U[s]): o.write('%d %s %d\n'%(i,h,g))
        n+=len(L); continue
    k=0; drop=[]
    for h,g in U[s]:
        W={x:v for x,v in ((x,sum(c*pt[0]**a*pt[1]**b for (a,b),c in t.items())) for x,t in used(raw(s>>12,g,tuple(int(x,16)-6 for x in h))).items()) if v}; ok=False
        if k<len(L):
            V=val(L[k][1])
            if set(V)==set(W): x=next(iter(V)); q=V[x]/W[x]; ok=all(V[y]==q*W[y] for y in V)
        if ok: o.write('%d %s %d\n'%(L[k][0],h,g)); k+=1; n+=1
        else: drop.append(len(W))
    print('%d:%d'%(s>>12,s&4095),'relations',len(L),'matched',k,'codes without relation',len(drop),'number of labels of these rows',collections.Counter(drop))
print('codes',n,'of',ne)
