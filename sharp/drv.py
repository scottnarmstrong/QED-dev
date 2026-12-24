import subprocess,itertools,random
from data import *; from fan import *
P=(1<<61)-1
def prep(F,d=4,useS=True,sel=None):
    V,m2=geom(F); G=dict(F)
    if not useS: G['S']=[]
    M=merged(G); 
    MF=merged(F); nu=[max(0,max(l[i] for l in MF)) for i in range(9)]
    if sel: M={l:c for l,c in M.items() if sel(l)}
    T=[]
    for l,c in M.items():
        v=ev(c,d)*(F['sign']**(sum(l)%2))
        if v%P: T.append(([nu[i]-l[i] for i in range(9)],v%P))
    return V,m2,nu,T
def run(pr,ws,d=4,cut=2,seed=1,exe='./eng4'):
    V,m2,nu,T=pr
    s=' '.join(str(x) for r in V for x in r)+'\n'+' '.join(map(str,m2))+'\n'+' '.join(map(str,nu))+'\n%d %d\n'%(d%P,len(T))
    s+='\n'.join(' '.join(map(str,a))+' '+str(c) for a,c in T)+'\n'
    s+='\n'.join('%d %d 0 0 '%(cut,seed)+' '.join(map(str,w))+' 1'*9 for w in ws)+'\n'
    o=subprocess.run([exe],input=s,capture_output=True,text=True).stdout.split('\n')
    return [tuple(map(int,l.split())) for l in o if l]
def full(L,w,fill=0):
    v=[fill]*9
    for i,x in zip(L,w): v[i]=x
    return v
def normrays(F):
    V,m2=geom(F); M=merged(F); nu=[max(0,max(l[i] for l in M)) for i in range(9)]
    L=[i for i in range(9) if nu[i]>0]; U,Fp=UF(V,m2,L); n=len(L)
    R,_=rays([U,Fp],n); out=[('scale',tuple([1]*n))]
    S=set(R)|{tuple(int(i in s) for i in range(n)) for k in range(1,n) for s in itertools.combinations(range(n),k)}
    for w in sorted(S):
        o=order(Fp,w)-order(U,w); out.append(('ray' if w in R else 'face',tuple(x-o for x in w)))
    return L,out
