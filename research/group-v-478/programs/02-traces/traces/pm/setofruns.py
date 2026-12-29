"""the set of each of the 269 runs (with the function of plans/v/fourloop/src/ct.py that the host sums use)"""
import sys,collections; sys.dont_write_bytecode=True
F=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/'); sys.path[:0]=[F+'src',((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/pm')]
src=open(F+'src/ct.py').read(); a=src.index("with open(D+'/ct.jobs','w')"); b=src.index("T=defaultdict(list)"); c=src.index("def one(")
sys.argv=['ct.py','4',F+'w','1']; ns={}; exec(src[:a]+src[b:c],ns)
from ctform import SET
jobs={int(x[0]):x for x in (l.split() for l in open(F+'w/bare.jobs'))}; cnt=collections.Counter(); lan=collections.Counter(); hs=collections.defaultdict(set)
run={l.split()[0]:int(l.split()[3]) for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm/allcount.txt')) if l.startswith('D')}
lab={l.split()[0]:int(l.split('|')[1].split()[0]) for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm/labcount2.txt')) if l.startswith('D')}; ll=collections.Counter()
for d,n in run.items():
    j=jobs[int(d[1:])]; p,q,z=ns['profile'](j[2],int(j[3])); S=SET[z,min(p,q)]; cnt[S]+=1; lan[S]+=n; ll[S]+=lab[d]; hs[S].add(int(j[6]))
for S in sorted(cnt): print('set',S,'runs',cnt[S],'lanes of the runs',lan[S],'of the change to labels',ll[S],'hosts with words',len(hs[S]),'estimate %.2f hours'%(1.61*lan[S]/168535213))
use=collections.defaultdict(set)
for m,c,combos in ns['prods']:
    S=ns['setof'](m)
    for f,js in combos:
        for x in js: use[x].add(S)
print('factor traces',len(use),'used by set 1',sum(1 in v for v in use.values()),'only by set 1',sum(v=={1} for v in use.values()),'in several sets',sum(len(v)>1 for v in use.values()))
for d in run:
    j=jobs[int(d[1:])]
    if j[2]=='ABCDABCD': p,q,z=ns['profile'](j[2],int(j[3])); print(d,j[2],j[3],'set',SET[z,min(p,q)],'host',j[6],run[d])
if __name__=='__main__':
    al={l.split()[0]:l.split() for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm/allcount.txt')) if l.startswith('D')}; o=collections.defaultdict(list)
    for d in run:
        j=jobs[int(d[1:])]; p,q,z=ns['profile'](j[2],int(j[3])); o[SET[z,min(p,q)]].append((run[d],d,'%s:%s:%s:%s'%(al[d][1],al[d][2],al[d][4],al[d][5])))
    for S in o: open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm/set%d.lst')%S,'w').write(''.join('%s %s %d\n'%(d,w,n) for n,d,w in sorted(o[S])))
