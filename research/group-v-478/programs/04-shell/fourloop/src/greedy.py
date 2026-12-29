"""greedy.py CMFILE q ORDERFILE OUT : first labels in the given order whose images modulo h are independent (they generate the module, Nakayama)"""
import sys, numpy as np
def load(fn):
    f=open(fn,'rb'); rk,n=np.fromfile(f,dtype=np.int64,count=2); d=np.fromfile(f,dtype=np.dtype([('id','<i8'),('r','<u4',(int(rk),))]),count=int(n)); return int(rk),{int(i):k for k,i in enumerate(d['id'])},d['r'].astype(np.int64)
def greedy(M,at,order,q,rk,forced=()):
    E=np.zeros((rk,rk),dtype=np.int64); piv=[]; pick=[]; k=0
    for x in order:
        if x not in at: continue
        r=M[at[x]].copy()
        if k:
            c=r[piv]; nz=np.nonzero(c)[0]
            if len(nz): r=(r-(c[nz]%q)@E[nz]%q)%q      # E fully reduced
        j=np.nonzero(r)[0]
        if not len(j): continue
        j=int(j[0]); r=r*pow(int(r[j]),-1,q)%q
        if k:
            c=E[:k,j].copy(); nz=np.nonzero(c)[0]; E[nz]=(E[nz]-c[nz][:,None]*r)%q
        E[k]=r; piv.append(j); pick.append(x); k+=1
        if k==rk: break
    return pick
if __name__=='__main__':
    rk,at,M=load(sys.argv[1]); q=int(sys.argv[2]); o=[int(l.split()[0]) for l in open(sys.argv[3])]; p=greedy(M,at,o,q,rk); open(sys.argv[4],'w').writelines('%d\n'%x for x in p); print('picked',len(p),'of',rk)
