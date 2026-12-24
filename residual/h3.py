import pickle,sys,os
import rb2; from rb2 import *
sel=lambda p,f:{k:v for k,v in p.items() if f(k)}
if not os.path.exists('rb_h.pkl'):
    import uv; from uv import Fam
    f=Fam('h'); V,m2,nu,T=f.pr; c=inner(V,m2,T,uv.P); pickle.dump(c,open('rb_h.pkl','wb'))
c=pickle.load(open('rb_h.pkl','rb')); 
if __name__=='__main__':
    print(len(c),'max w1,w2',max(k[0] for k in c),max(k[2] for k in c),'max x',max(k[1] for k in c),'max ij',max(k[4] for k in c),max(k[5] for k in c))
    sw=lambda k:(k[2],k[3],k[0],k[1])+k[4:]
    print('symmetric A<->B',c=={sw(k):v for k,v in c.items()})
    for ij in ((0,0),(0,1),(1,0)): print('c',ij,show({k:v for k,v in c.items() if k[4:]==ij}))
    # on-shell mass density factor
    rho=pa(pa(mono(2,x1=1),mono(1,x1=2)),mono(-1,x1=3)); K=pa(W1,mono(3,w1=1,x1=1)); os_=pa(K,rho)
    osB={sw(k):v for k,v in os_.items()}
    # c11 = coefficient structure
    c00=sel(c,lambda k:k[4:]==(0,0)); q=pm(os_,osB); r=[(c00.get(k,0)/v) for k,v in q.items()]; print('c00 = const * mA*mB:',set(r),len(c00)==len(q))
sw=lambda k:(k[2],k[3],k[0],k[1])+k[4:]
swp=lambda p:{sw(k):v for k,v in p.items()}
rho=pa(pa(mono(2,x1=1),mono(1,x1=2)),mono(-1,x1=3))
def Mof(p):    # mass-insertion cofactor of block A: w1-part = w1[(1+3x)M+(3x-2)N]
    M={}; r={k for k in p if k[0]==1}; assert all(k[1]<=1 for k in r)
    for t in {k[2:] for k in r}: add(M,(0,0)+t,(p.get((1,0)+t,0)+Q(2,3)*p.get((1,1)+t,0))/3)
    return M
def Aos(p): return pa(sel(p,lambda k:k[0]==1),pm(rho,Mof(p)))
def Bos(p): return swp(Aos(swp(p)))
if __name__=='__main__':
    g=pa(c,Aos(c),-1); g=pa(g,Bos(g),-1); wt=lambda k:2*k[4]+k[5]
    for n in (0,1): print('(1-A)(1-B) c, C-weight',n,show(sel(g,lambda k:wt(k)==n)) or 0)
    gb=pa(c,Bos(c),-1)
    print('(1-B)c C-weight 1:',show(sel(gb,lambda k:wt(k)==1)))
    s=lambda k:2*k[0]+k[1]+wt(k)
    for n in (0,1,2): print('(1-B)c soft D weight',n,show(sel(gb,lambda k:s(k)==n)) or 0)
