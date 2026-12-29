"""allcount.py WORKERS : best start of each of the 269 different words/places, lanes in the flat form (genf of base/), nothing else.
starts 7,9,..,17 and both directions; each start stops when it is above the best of the place so far"""
import sys,time,collections
sys.dont_write_bytecode=True; B=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm/base'); sys.path.insert(0,B)
from concurrent.futures import ProcessPoolExecutor
import genf
from genf import *
genf.benes=lambda p:([0]*len(p),1)
CAP=[None]
class Big(Exception): pass
old=genf.G.step
def step(s,*a):
    r=old(s,*a)
    if CAP[0] and s.st['m']>CAP[0]: raise Big()
    return r
genf.G.step=step
def one(a):
    num,w,g=a; best=None; t=time.time()
    for s,rv in ((15,1),(11,0),(13,1),(13,0),(11,1),(9,0),(9,1),(17,1),(15,0),(17,0),(7,1),(7,0)):
        CAP[0]=best[0] if best else None
        try: J=job(w,g); A,X,Y,log=build(J,g,s,rv)
        except Big: continue
        except (AssertionError,IndexError,ValueError,KeyError) as e: err=repr(e)[:60]; continue
        best=(A.st['m'],s,rv,A.st['maxm'],A.st['m*st'],sum(len(l) for r in (X,Y) for _,l in A.regs[r]),A.st['n'])
    return num,w,g,best,time.time()-t,None if best else err
if __name__=='__main__':
    L=[]
    for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/target/study/mirror-orbits.tsv')).read().split('\n')[1:]:
        if l: x=l.split('\t'); L.append((x[0],x[4],int(x[5])))
    print(len(L),flush=True); done=set()
    try: done={l.split()[0] for l in open('allcount.txt') if l.startswith('D')}
    except OSError: pass
    L=[a for a in L if a[0] not in done]
    with ProcessPoolExecutor(int(sys.argv[1])) as ex:
        from concurrent.futures import as_completed
        for f in as_completed([ex.submit(one,a) for a in L]):
            num,w,g,b,t,e=f.result(); open('allcount.txt','a').write(' '.join(map(str,(num,w,g,*(b or ('none',e)),'%.0f'%t)))+'\n')
    open('allcount.txt','a').write('END\n')
