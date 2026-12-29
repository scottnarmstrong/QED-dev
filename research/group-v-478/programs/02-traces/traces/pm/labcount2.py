"""labcount.py: the change to labels for each of the 269 runs from its best start: exact lanes, comparison with the bare list"""
import sys,time; sys.dont_write_bytecode=True; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm'))
import labgen; from labgen import *
from lab2 import labels2
from concurrent.futures import ProcessPoolExecutor,as_completed
genf.benes=lambda p:([0]*len(p),1)
class Ser:
    def map(s,f,l): return map(f,l)
def one(a):
    t=time.time(); rep,w,g,_,st,rv=a[:6]; g=int(g)
    try:
        J=job(w,g); B,X,Y,log=build(J,g,int(st),int(rv)); fl=lambda r:[(0,[((c<<EX)+k,x) for c,l in B.regs[r] for k,x in l])] if B.regs[r] else []
        A,starts,end,lines,pos5,stat,inf=labels2(J,g,fl(Y),fl(X),B.bd[Y],B.bd[X],48,Ser())
        return a[:6],A.st['m'],A.st['maxm'],[max(z) for z in zip(*A.ineq)],stat,compare(rep,J,g,A,end,A.T,lines,pos5),sum(len(l) for _,l in A.regs[end]),time.time()-t
    except Exception as e: return a[:6],'error',repr(e)[:200],'','','','',time.time()-t
if __name__=='__main__':
    L=[l.split() for l in open('allcount.txt') if l.startswith('D')]; L.sort(key=lambda a:-int(a[3])); o=open('labcount2.txt','w')
    with ProcessPoolExecutor(6) as ex:
        for f in as_completed([ex.submit(one,a) for a in L]):
            a,m,mx,q,st,c,n,t=f.result(); print(*a,'|',m,mx,q,'|',st,'|',c,'|',n,'%.0f'%t,file=o,flush=True)
    print('END',file=o,flush=True)
