"""Integration-by-parts reduction search; argument 1 or 2 selects the stage. Writes de1/de2/de3a."""
from trace import *
import os,time,resource,sys,store
P=1000000007
def mod(r):
    return {i:m for i,x in r.items() if (m:=int(x(173,311))%P)}
def info(*a):
    print('%.1fs'%time.process_time(),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,'MB',*a,flush=True)
def normrow(r):
    g=None
    for v in r.values():
        g=v if g is None else g.gcd(v)
        if g==1:return r
    return {i:v//g for i,v in r.items()} if g else {}
def elim(r,i,t):
    if i not in r:return r
    a,b=r[i],t[i]
    g=a.gcd(b)
    a,b=a//g,b//g
    rr={j:x*b for j,x in r.items() if j!=i}
    for j,x in t.items():
        if j!=i:add(rr,j,-x*a)
    return normrow(rr)
class Solver:
    def __init__(self,M):
        self.M=M
        self.modrows={};self.src={};self.full={}
        self.done=set();self.count=0
        self.keep=set();self.ref={}
    @cache
    def key(self,i):
        k,e=i
        t=self.M.sec[k].t;D=sum(e[:t])-t;U=-sum(e[t:])
        return (k,D+U,U,e)
    def solve(self,r):
        m=mod(r);deps=[]
        while m:
            i=max(m,key=self.key)
            if i not in self.modrows:
                inv=pow(m.pop(i),-1,P)
                self.modrows[i]={j:(x*inv)%P for j,x in m.items()}
                self.src[i]=(r,deps)
                return
            deps.append(i)
            x=m.pop(i)
            for j,y in self.modrows[i].items():
                z=(m.get(j,0)-x*y)%P
                if z:m[j]=z
                elif j in m:del m[j]
    def gen(self,k,D,U):
        if (k,D,U) in self.done:return
        self.done.add((k,D,U))
        rows=list(self.M.eqs(k,D,U))
        self.count+=len(rows)
        for n,r in enumerate(rows):self.ref[id(r)]=(k,D,U,n)
        for r in sorted(rows,key=lambda r:(max(map(self.key,r)),len(r))):self.solve(r)
    def base(self,depth=1):
        for t in range(depth+1):
            for D in range(t+1):
                for a in self.M.S:self.gen(a.k,D,t-D)
            info('depth',t,self.count,len(self.src))
    def rest(self,r):
        m=mod(r);ans={}
        while m:
            i=max(m,key=self.key)
            x=m.pop(i)
            if i not in self.modrows:ans[i]=x;continue
            for j,y in self.modrows[i].items():
                z=(m.get(j,0)-x*y)%P
                if z:m[j]=z
                elif j in m:del m[j]
        return ans
    def close(self,r):
        seen=set(self.rest(r));todo=seen.copy()
        while todo:
            i=todo.pop()
            p,_=self.M.de(i)
            for j in self.rest(p):
                if j not in seen:
                    seen.add(j)
                    if self.key(j)[1]<=2:todo.add(j)
        return sorted(seen,key=self.key)
    def row(self,i):
        if i in self.full:return self.full[i]
        r,deps=self.src[i]
        for j in deps:r=elim(r,j,self.row(j))
        assert max(r,key=self.key)==i
        self.full[i]=r
        return r
    def reduce(self,r,h=1):
        w=(-1,())
        z=r.copy();z[w]=one*h
        while True:
            i=max((i for i in z if i in self.src),key=self.key,default=None)
            if i is None:break
            self.keep.add(i)
            z=elim(z,i,self.row(i))
        return z,z.pop(w)
def desc(i):
    k,e=i
    return str(k)+''.join('d'+str(j)*int(n-1) if n>1 else 'u'+str(j)*-n if n<0 else '' for j,n in enumerate(e))
def fmt(v):
    return ' '.join(map(desc,v))
def dump(rh):
    r,h=rh
    return ({i:{e:int(x) for e,x in v.to_dict().items()} for i,v in r.items()},{e:int(x) for e,x in (one*h).to_dict().items()})
def load(rh):
    r,h=rh
    return {i:C.from_dict(v) for i,v in r.items()},C.from_dict(h)
if __name__=='__main__':
    L=int(sys.argv[1]);M=Model(L)
    r,h=tracevec(M)
    info('start',len(r))
    sol=Solver(M);sol.base(1)
    assert L in (1,2), "use build.py for three loops"
    info('tracing')
    out=sol.reduce(r,h)
    info('trace',len(sol.full),len(sol.keep),fmt(out[0]),out[1].factor())
    seen=set()
    A={}
    todo=set(out[0])
    while todo:
        i=min(todo,key=sol.key);todo.remove(i)
        seen.add(i)
        b=sol.reduce(*M.de(i))
        A[i]=dump(b)
        todo.update(set(b[0])-seen)
        info(desc(i),len(sol.full),fmt(b[0]),b[1].factor())
    store.dump((dump(out),A),open('de%d.json'%L,'w'))
