"""ct.py N DIR THREADS : bare part and counterterm products of order N as labels of DIR/hosts.map. Sum = 8(d-1)(d-2) b_N, d-dimensional spin algebra.
Writes DIR/ct.jobs, DIR/ct.tr (traces of the factors), and for every product DIR/prod/<k>.d (coefficients integer polynomials in d divided by SC) with the list DIR/prod.tsv.
N=4: products only (the bare 518 come from bare.tr); N<4: the bare part too."""
import sys,os,itertools,subprocess
from collections import defaultdict
from fractions import Fraction as Fr
from ctform import series,setof,tri
n=int(sys.argv[1]); D=sys.argv[2]; nt=sys.argv[3]
t=open(D+'/hosts.map').read().split(); NF,L,N,n0=map(int,t[:4]); assert L==n; ix={}; k=0
for i in range(L):
    for j in range(i,L): ix[i,j]=k; k+=1
for i in range(L): ix[i,L]=k; k+=1
hostel=[]
for f in range(NF):
    i=4+f*(N*N+n0); s={}
    for a in range(n0):
        r=[int(x) for x in t[i+N*a:i+N*a+N]]
        if any(r[ix[j,L]] for j in range(L)): s[sum(1<<j for j in range(L) if r[ix[j,j]])]=a
    hostel.append(s)
def words(l):
    out=[]
    def go(w,op,m):
        if len(w)==2*l: out.append(w); return
        if m<l: go(w+chr(65+m),op|{m},m+1)
        for c in sorted(op):
            if len(op)>1 or len(w)==2*l-1: go(w+chr(65+c),op-{c},m)
    go('A',{0},1); return out
def act(w):
    v=0; r=[]
    for c in w[:-1]: v^=1<<(ord(c)-65); r.append(v)
    return r
W={l:words(l) for l in range(1,5)}; assert [len(W[l]) for l in range(1,5)]==[1,2,10,74]
def profile(w,g):
    a=b=x=0
    for c in set(w):
        i,j=w.index(c),w.rindex(c)
        if j<=g: a+=1
        elif i>g: b+=1
        else: x+=1
    return a,b,x
def pieces(fac):
    """list of (kind,word,probe,l,r)"""
    if fac[0]=='S': return [('S',w,-1,fac[3],0) for w in W[fac[2]]]
    K,i,j,k,l,r=fac; return [(K,w,g,l,r) for w in W[i+j+k] for g in range(2*(i+j+k)-1) if profile(w,g)==(i,j,k)]
def host(sets):
    """(family, perm) : photon a -> host photon perm[a]"""
    for f in range(NF):
        for p in itertools.permutations(range(L)):
            if all(sum(1<<p[b] for b in range(L) if a>>b&1) in hostel[f] for a in sets): return f,p
    raise Exception(('no host',sets))
hc={}; jobs={}
def job(pc,f,p):
    key=pc+(f,''.join(map(str,p)))
    if key not in jobs: jobs[key]=len(jobs)+1
    return jobs[key]
B=series(n); prods=[]
for m,c in sorted(B.items(),key=lambda x:(setof(x[0]) if n==4 else 0,len(x[0]),str(x[0]))):
    if n==4 and len(m)==1: continue
    combos=[]
    for ch in itertools.product(*[pieces(x) for x in m]):
        off=0; u=set(); ofs=[]
        for pc in ch: u|={a<<off for a in act(pc[1])}; ofs.append(off); off+=len(pc[1])//2
        u=frozenset(u)
        if u not in hc: hc[u]=host(u)
        f,p=hc[u]; combos.append((f,[job(pc,f,p[o:o+len(pc[1])//2]) for pc,o in zip(ch,ofs)]))
    prods.append((m,c,combos))
with open(D+'/ct.jobs','w') as o:
    for k,i in jobs.items(): print(i,*k,file=o)
print('products',len(prods),'combinations of words',sum(len(x[2]) for x in prods),'traces',len(jobs),'topologies',len(hc),flush=True)
subprocess.run([((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/fourloop/tr'),D+'/hosts.map',D+'/ct.jobs',D+'/ct.tr',nt],check=True)
T=defaultdict(list)
for l in open(D+'/ct.tr'):
    x=l.split(); T[int(x[0])].append((tuple(map(int,x[1:1+N])),[int(y) for y in x[2+N:]]))
def one(m,c,combos):
    # normalization: P/2, C/8, S/4, each with SC=2^12
    nrm=Fr(c)
    for x in m: nrm/={'P':2,'C':8,'S':4}[x[0]]
    tot={}
    for f,js in combos:
        cur={(0,)*N:[1]}
        for j in sorted(js,key=lambda j:len(T[j])):
            new={}
            for e,a in cur.items():
                for g,b in T[j]:
                    h=tuple(map(int.__add__,e,g)); q=new.setdefault(h,[0]*(len(a)+len(b)+1))
                    if len(q)<len(a)+len(b): q+=[0]*(len(a)+len(b)-len(q))
                    for i,y in enumerate(a):
                        if y:
                            for k,z in enumerate(b): q[i+k]+=y*z
            cur=new
        for e,a in cur.items():
            q=tot.setdefault((f,e),[0]*len(a))
            if len(q)<len(a): q+=[0]*(len(a)-len(q))
            for i,y in enumerate(a): q[i]+=y
    sc=nrm/Fr(4096)**len(m); return tot,sc
def run(i):
    m,c,combos=prods[i]; tot,sc=one(m,c,combos); nl=0
    with open(D+'/prod/%d.d'%(i+1),'w') as o:
        for (f,e),q in sorted(tot.items()):
            r=[(a,y*sc) for a,y in enumerate(q) if y]
            if r: nl+=1; print(1,f,*e,len(r),' '.join('%d 0 %s'%x for x in r),file=o)
    return i,nl,max((-sum(x for x in e if x<0) for (f,e) in tot),default=0)
if __name__=='__main__':
    import multiprocessing as mp; os.makedirs(D+'/prod',exist_ok=True)
    with mp.get_context('fork').Pool(int(nt)) as p, open(D+'/prod.tsv','w') as o:
        print('number\tset\tL,R,X\tinteger\tfactors\tlabels',file=o)
        for i,nl,mx in p.imap(run,range(len(prods))):
            m,c,_=prods[i]; print(i+1,setof(m) if n==4 else 0,','.join(map(str,tri(m))),c,' '.join(''.join(map(str,x)) for x in m),nl,sep='\t',file=o); 
            if mx>5: print('product',i+1,'numerators',mx)
