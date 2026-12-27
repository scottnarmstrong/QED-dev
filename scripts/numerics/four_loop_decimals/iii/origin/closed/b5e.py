exec(open('b5c.py').read().split('from collections')[0])
import copy
def eig(s):
    o={}
    for k in (0,3,4,'oo'):
        l=[]
        for f,m in resmat(s,B,k).charpoly().factor()[1]:
            assert f.degree()==1; l+= [-f[0]/f[1]]*m
        o[k]=tuple(sorted(l))
    return o
def simple(s): return max(x.d[k] for r in s.A.values() for x in r.values() for k in range(5))<=1 and max(deginf(x) for r in s.A.values() for x in r.values())<=-1
tgt={0:(fmpq(0),)*4+(H,),3:(-H,-H)+(fmpq(0),)*3,4:(fmpq(0),)*4+(H,),'oo':(fmpq(0),)*5}
def dist(e): return sum(abs(x-y) for k in tgt for x,y in zip(e[k],tgt[k]))
def cp(s): t=Sys({},B); t.A={i:dict(r) for i,r in s.A.items()}; t.S={i:dict(r) for i,r in s.S.items()}; return t
import heapq
st=start(); front=[(dist(eig(st)),0,0,st,[])]; seen=set(); cnt=0; found=[]; best=[]
while front and len(found)<6 and cnt<1500:
    d,dep,_,s,path=heapq.heappop(front)
    e=eig(s)
    if d==0: found.append((sum(len(r) for r in s.A.values()),path,s)); print('found',len(path),path,found[-1][0]); continue
    if dep>=6: continue
    for k1 in (0,3,4,'oo'):
        for a in set(e[k1]):
            for k2 in (0,3,4,'oo'):
                if k2==k1: continue
                for b in set(e[k2]):
                    for pk in range(2):
                        t=cp(s)
                        if not balance(t,B,k1,a,k2,b,(pk,0)): break
                        cnt+=1
                        if not simple(t): continue
                        g=eig(t); key=(str(sorted((str(k),str(v)) for k,v in g.items())),sum(len(r) for r in t.A.values()),str(sorted(str(x) for r in t.A.values() for x in r.values())))
                        if key in seen: continue
                        seen.add(key); best.append((dist(g),str({str(k):[str(x) for x in v] for k,v in g.items()}),path+[(k1,str(a),k2,str(b),pk)])); heapq.heappush(front,(dist(g),dep+1,cnt,t,path+[(k1,str(a),k2,str(b),pk)]))
found.sort(key=lambda x:x[0]); print(cnt)
for n,p,s in found[:2]:
    print(n,p); [print('   ',[str(s.A[i].get(j,0)) for j in B]) for i in B]; print(' S',[[str(s.S[i].get(j,0)) for j in B] for i in B])
pickle.dump([(n,p) for n,p,s in found],open('bal.pkl','wb'))

best.sort(key=lambda x:(x[0],len(x[2])))
for b in best[:14]: print(b)

pickle.dump([b[2] for b in best[:300]],open('bal.pkl','wb'))
