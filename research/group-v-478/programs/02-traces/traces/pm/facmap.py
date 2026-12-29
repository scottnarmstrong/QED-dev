# facmap.py: rows of the list (factors.txt) and the independent traces (fourloop/w/ct.jobs, ct.tr): row -> job
import re
P=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/')
JOBS={}
for l in open(P+'fourloop/w/ct.jobs'):
    i,k,w,g,l_,r,f,p=l.split(); JOBS[k,w,int(g),int(l_),int(r),int(f),p]=int(i)
class Row: pass
def rows():
    out=[]
    for l in open(P+'ideas/check-count/pm/whole/read2/factors/factors.txt'):
        if l[0]=='#': continue
        n,key,h,s,fac,ls=[x.strip() for x in l.split('|')]; R=Row(); R.n=int(n); R.key=key; R.host=int(h); R.sets=eval(s); R.fac=fac
        R.lines=[(a.strip(),eval(b)) for a,b in (x.split('=') for x in re.split(r'[;,] (?=[0-9o*]+ =)',ls))] if ls.count('=')>1 else [(ls.split('=')[0].strip(),eval(ls.split('=')[1]))]
        k,rest=fac.split(' ',1); R.kind=k; w=eval(rest[:rest.index(']')+1]); nums=dict(zip(rest[rest.index(']')+1:].split()[::2],map(int,rest[rest.index(']')+1:].split()[1::2])))
        R.w=w; R.place=nums.get('place'); R.j=nums['j']; R.k=nums.get('k',0); out.append(R)
    return out
def find(R):
    nm=[]; [nm.append(x) for x in R.w if x not in nm]; w=''.join(chr(65+nm.index(x)) for x in R.w); K={'pauli':'P','charge':'C','mass':'S'}[R.kind]
    p=''.join(map(str,nm)); g=-1 if K=='S' else R.place-1
    return [(z,i) for z,i in JOBS.items() if z[:6]==(K,w,g,R.j,R.k,R.host) and z[6].startswith(p)] ,(K,w,g,R.j,R.k,R.host,p)
if __name__=='__main__':
    q=rows(); print(len(q),sum(len(r.lines) for r in q),sum(len(r.lines) for r in q if r.sets!=[3]),sum(r.sets!=[3] for r in q)); bad=[r.n for r in q if not find(r)[0]]; print('no job',len(bad),bad[:20]); print(find(q[60]),find(q[61]),vars(q[62])); print([vars(r) for r in q if len(r.lines)>2][:1])
