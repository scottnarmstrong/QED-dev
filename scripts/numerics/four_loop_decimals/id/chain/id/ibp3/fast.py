"""Fast exact elimination over polynomials in d and s."""
import store
from reduce import *
class Fast(Solver):
    def solve(self,r):
        k=max(r)[0]
        m=mod({j:y for j,y in r.items() if j[0]==k});deps=[]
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
    def walk(self,r):
        seen=set();dep=set();todo=list(r)
        while todo:
            i=todo.pop()
            if i in seen:continue
            seen.add(i)
            if i in self.src:
                p,deps=self.src[i];todo.extend(p);todo.extend(deps)
            else:dep.add(i)
        return sorted(dep,key=self.key)
    def row(self,i):
        if i in self.full:return self.full[i]
        r=self.localized(i)
        assert max(r,key=self.key)==i,(i,max(r,key=self.key))
        while True:
            j=max((a for a in r if a!=i and a in self.src),key=self.key,default=None)
            if j==None:break
            r=elim(r,j,self.row(j))
        self.full[i]=r
        if len(self.full)%200==0:info('rows',len(self.full),desc(i),len(r))
        return r
    def localized(self,i):
        if i in self.local:return self.local[i]
        if i not in self.src:return {}
        r,deps=self.src[i]
        for j in deps:r=elim(r,j,self.localized(j))
        assert max(r,key=self.key)==i
        self.local[i]=r
        return r
    def rest(self,r):
        m=mod(r);ans={}
        while m:
            i=max(m,key=self.key)
            x=m.pop(i)
            if i not in self.modrows:ans[i]=x;continue
            if i not in self.mfull:
                self.mfull[i]=mod(self.src[i][0])
                for j in self.src[i][1]:
                    self.rest_single(j)
                    self.kill(i,j)
            t=self.mfull[i];v=x*pow(t[i],-1,P)%P
            for j,y in t.items():
                if j==i:continue
                z=(m.get(j,0)-v*y)%P
                if z:m[j]=z
                elif j in m:del m[j]
        return ans
    def rest_single(self,i):
        if i in self.mfull:return
        self.mfull[i]=mod(self.src[i][0])
        for j in self.src[i][1]:self.rest_single(j);self.kill(i,j)
    def kill(self,i,j):
        m=self.mfull[i];t=self.mfull[j]
        v=m[j]*pow(t[j],-1,P)%P
        for k,y in t.items():
            z=(m.get(k,0)-v*y)%P
            if z:m[k]=z
            elif k in m:del m[k]
    def close(self,r):
        self.mfull={}
        seen=set(self.rest(r));todo=seen.copy()
        while todo:
            i=todo.pop()
            if self.key(i)[1]>1:continue
            p,_=self.M.de(i)
            for j in self.rest(p):
                if j not in seen:
                    seen.add(j)
                    todo.add(j)
        return sorted(seen,key=self.key)
def make(M):
    sol=Fast(M)
    sol.local={}
    sol.base(1)
    for a in M.S:
        for D in range(3):sol.gen(a.k,D,2-D)
    info('depth 2',sol.count,len(sol.src))
    return sol
def gettrace(M):
    f='trace%d.json'%M.L
    if os.path.exists(f):return load(store.load(open(f,'r')))
    r=tracevec(M);store.dump(dump(r),open(f,'w'));return r
if __name__=='__main__':
    M=Model(3)
    r,h=gettrace(M)
    sol=make(M)
    print('close',fmt(sol.close(r)),flush=True)
    print('walk',fmt(sol.walk(r)),flush=True)
