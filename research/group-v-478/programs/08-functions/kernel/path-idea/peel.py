from collections import Counter,defaultdict,deque
import heapq,sys,math,pickle,os
P=os.environ['H']+'/plans/v/pilot3/'
W=P+'set3/w/'
D=P+'data/'
def peel(eq,val,alpha=0.5,beta=1.5,choose2=True):
    vc={m:[] for m in val}
    adj={r:set(x for x in xs if x in val) for r,xs in eq.items()}
    for r,xs in adj.items():
        for m in xs: vc[m].append(r)
    q=deque(r for r in adj if len(adj[r])==1)
    # prefer cheap variables exposing incident pairs
    cost={m:max(1,val[m])**alpha for m in val}
    w=[0,0,1]+[1/(i-1)**beta for i in range(3,max([len(xs) for xs in adj.values()]+[2])+1)]
    score={m:sum(w[len(adj[r])] for r in es) for m,es in vc.items()}
    hp=[(-s/cost[m],m) for m,s in score.items()];heapq.heapify(hp)
    seeds=[];steps=[]
    while vc:
        if q:
            r=q.popleft()
            if not adj[r]:continue
            m=next(iter(adj[r]))
        else:
            while True:
                s,m=heapq.heappop(hp)
                if m in vc: break
            r=None;seeds.append(m)
        steps.append((m,r))
        for t in vc.pop(m):
            a=adj[t]; a.remove(m)
            if len(a)==1:q.append(t)
            elif len(a)>1:
                d=w[len(a)]-w[len(a)+1]
                for l in a:
                    score[l]+=d;heapq.heappush(hp,(-score[l]/cost[l],l))
    return seeds,steps
def four():
    f=open(W+'n7.poly'); nl,ne,nr=map(int,f.readline().split()); E=[]
    for _ in range(ne+nr):
        t=f.readline().split(); p=1; r=[]
        for _ in range(int(t[0])): r.append(int(t[p])); p+=2+4*int(t[p+1])
        E.append(r)
    pv=dict((int(a),int(b)) for a,b in (l.split() for l in open(W+'piv9.txt')))
    dg={i:(k,n,r) for t,i,k,n,r in pickle.load(open(W+'gR.u.dg','rb')) if t=='L'}
    K={};S={}
    for t in open(W+'n7.lab'):
        l,k,s=t.split(' ',3)[:3];K[int(l)]=int(k);S[int(l)]=s
    return E[:ne],E[ne:],pv,dg,K,S
def three():
    from array import array
    b=array('q');b.frombytes(open(D+'t3l1_4_c.sys','rb').read()); p=2; E=[]
    for e in range(b[1]):
        m=b[p];p+=1;r={}
        for _ in range(m):
            l,k=b[p:p+2];p+=2;c={}
            for _ in range(k):
                i,j,v=b[p:p+3];p+=3
                assert i==0
                c[j]=c.get(j,0)+v
            if any(c.values()):r[l]=[c.get(j,0) for j in range(max(c)+1)]
        E.append(r)
    assert p==len(b)
    return E
if __name__=='__main__':
    E=three(); T=defaultdict(list)
    for i,r in enumerate(E):
        for j in r:T[j].append(i)
    _,lam=pickle.load(open(D+'lamZ.pkl','rb'))
    v=Counter()
    for (r,e),(n,d) in lam.items():v[e]+=len(n)
    print('three',len(E),len(T),len(v),sum(v.values()),sum(map(len,T.values())))
    for a in [0,.5,1]:
        seeds,steps=peel(T,v,a)
        print(a,len(seeds),sum(v[x] for x in seeds),sum(1 for r,e in lam if e in set(seeds)) if False else '')
    E,R,pv,dg,K,S=four()
    v={i:n*(r[0]+1)*(r[3]+1) for i,(k,n,r) in dg.items() if i in pv}
    print('four',len(E),len(pv),len(dg),len(v),sum(v.values()),'missing',len(set(dg)-set(pv)))
    eq={e:E[e] for e in pv.values()}
    for a in [0,0.35,.7,1.0]:
        seeds,steps=peel(eq,v,a)
        print(a,len(seeds),sum(v[x] for x in seeds),sum(dg[x][1] for x in seeds),Counter(K[x] for x in seeds))
        print('box count by lines',[(k,sum(v[x] for x in seeds if K[x]==k)) for k in range(4,9)])
    cols=defaultdict(list)
    for e,r in enumerate(E):
        for i in r:cols[i].append(e)
    for cut in [9,8,7,6,5,4]:
        seeds,steps=peel({i:r for i,r in cols.items() if K[i]>=cut},{e:1 for e,r in enumerate(E) if max(K[i] for i in r)>=cut})
        print('dual',cut,len(seeds),len(steps),Counter(max(K[i] for i in E[x]) for x in seeds))

