from finite import *
import pickle
MX={8:1,7:1,6:2,5:3,4:4,3:4}
done=set();fin={}
for r,m in G:
    m0=tuple(int(x>0) for x in m)
    if (r,m0) in done: continue
    done.add((r,m0)); n=sum(m0)
    L=[l for k in range(MX[n]+1) for l in dotted(m0,k)]
    p={l:P(r,l,2) for l in L}
    for z in range(3):
        c=[l for l in L if p[l]<=z]
        if c: break
    dm=min(sum(l) for l in c); k=sum(g[0]==r and tuple(int(x>0) for x in g[1])==m0 for g in G)
    # the lowest numbers of dots that give more labels than masters
    d=dm
    while len([l for l in c if sum(l)<=d])<k+3 and d<n+MX[n]: d+=1
    fin[r,m0]=(z,[l for l in c if sum(l)<=d])
    print(r,m0,k,'order',z,'labels',len(fin[r,m0][1]),'dots',dm-n,d-n)
pickle.dump(fin,open('fin.pkl','wb'))
for t in 'a0','a1','c0','c1':
    s=open(t+'.in').read().split('\n'); k=int(s[0]); i=1
    for _ in range(k): i+=1+int(s[i])
    open('f'+t+'.in','w').write('\n'.join(s[:i+1])+'\n0\n')
    W=set(); ph=int(t[1])
    for (r,m0),(z,L) in fin.items():
        if r==t:
            for l in L:
                W.add(l)
                if l[ph]: W.add(tuple(x+(j==ph) for j,x in enumerate(l)))
    open('f'+t+'.in.want','w').write(''.join(' '.join(map(str,l))+'\n' for l in sorted(W)))
    open('f'+t+'.sym','w').write(open(t+'.sym').read()); print(t,len(W))
