import sys,pickle,itertools,numpy as np
sys.dont_write_bytecode=True
from facets import Uf
from game import Sec
loc,image,G,bad=pickle.load(open('glue.pkl','rb'))
U={}
def sec(t,lab):
    if t not in U:U[t]=(Uf(t),{})
    u,S=U[t];m=sum(1<<i for i in range(9) if lab[i]>0)
    if m not in S:
        f=u.facets(m); S[m]=(f,Sec(f))
    return S[m]
def P(t,lab,hd):  # bound for the pole order of a label without numerators at dimension 2 hd
    f,s=sec(t,lab);v,R,Q,V=f
    x=(R[:,:-1]@np.array([lab[i] for i in v])+hd*R[:,-1])[s.keep]
    return s.val(tuple(min(1,int(a)) for a in x),True)
def dotted(lab,n):
    s=[i for i in range(9) if lab[i]>0]
    for add in itertools.combinations_with_replacement(s,n):
        l=[1 if x>0 else 0 for x in lab]
        for a in add:l[a]+=1
        yield tuple(l)
if __name__=='__main__':
    done=set()
    for r,m in G:
        m0=tuple(int(x>0) for x in m)
        if (r,m0) in done: continue
        done.add((r,m0)); k=sum(g[0]==r and tuple(int(x>0) for x in g[1])==m0 for g in G); n=sum(m0)
        try: print(r,''.join(map(str,m0)),'masters',k,'P of masters',[P(r,g[1],2) for g in G if g[0]==r and tuple(int(x>0) for x in g[1])==m0],end=' ')
        except TypeError as e: print(r,m0,k,'no facets'); continue
        for hd,mx in ((2,4),(3,5 if n>6 else 6)):
            out=[]
            for q in range(mx+1):
                a=[P(r,l,hd) for l in dotted(m0,q)]; out.append('%d:%s'%(q,'/'.join(str(a.count(z)) for z in range(4))))
            print('| d',2*hd,' '.join(out),end=' ')
        print(flush=True)
