"""plan.py: seeds, order of recovery and stored labels of every sector below the cut; from plan.py, with the hidden relations and the number of factors from the settings and files. Reads w/own.rec (degrees and factors of all values), w/factors3.pkl, w/ttr.ix. -> w/plan.pkl"""
from pconf import *
import sys,os,pickle,collections,math; import numpy as np
sys.path.insert(0,((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/kernel/path-idea')); os.environ.setdefault('H',(os.getenv('QED_WORK') or os.getcwd())); from peel import peel
F=pickle.load(open('w/factors3.pkl','rb')); nf=len(F); T=np.dtype([('l','i4'),('c','i4'),('a','i2'),('b','i2'),('v','i2'),('f','i2'),('e','u1',(nf,))]); assert os.path.getsize('w/own.rec')%T.itemsize==0,'w/own.rec has another number of factors'; R=np.fromfile('w/own.rec',dtype=T); FH=np.array([max(a for a,b in q) for q in F]); FM=np.array([max(b for a,b in q) for q in F])
A=(R['a']+1).astype('i8')*(R['b']-R['v']+1); idx=collections.defaultdict(list)
st=np.flatnonzero(np.r_[True,R['l'][1:]!=R['l'][:-1]]); en=np.r_[st[1:],len(R)]; rng={int(R['l'][s]):(int(s),int(e)) for s,e in zip(st,en)}; cs=np.r_[0,np.cumsum(A)]; own={l:int(cs[e]-cs[s]) for l,(s,e) in rng.items()}
f=open('w/n7.poly'); nl,ne,nr=map(int,f.readline().split()); piv=dict((int(a),int(b)) for a,b in (l.split() for l in open('w/piv9.txt'))); need={e:l for l,e in piv.items()}; E={}
for k in range(ne):
    l=f.readline()
    if k in need:
        t=l.split(); q=1; r=[]
        for _ in range(int(t[0])): r.append(int(t[q])); q+=2+4*int(t[q+1])
        E[k]=r
sec={}; lin={}
for l in open('w/n7.lab'): a=l.split(' ',4); sec[int(a[0])]=a[2]; lin[int(a[0])]=int(a[1])
B=collections.defaultdict(list)
for l in piv: B[sec[l]].append(l)
HID=set(C['hidden_relations'])|{C['relation_of_the_extra_label']}; TOP={int(x) for l in open('w/ttr.ix') for x in l.split()[5:]}
f=open('w/n7.poly'); f.readline()
for k in range(ne):
    l=f.readline()
    if k in HID:
        t=l.split(); q=1
        for _ in range(int(t[0])): TOP.add(int(t[q])); q+=2+4*int(t[q+1])
used=set(TOP)&set(rng); print('labels with value for rows and hidden relations',len(used),'functions',sum(rng[m][1]-rng[m][0] for m in used),'numbers',sum(own[m] for m in used)); P={}
for g,L in B.items():
    for l in L: used|={m for m in E[piv[l]] if m in rng and sec[m]!=g}
eH=R['e'].astype('i4')@FH; eM=R['e'].astype('i4')@FM; TT=collections.defaultdict(collections.Counter); ST=set()
for g,L in B.items():
    L=sorted(l for l in L if l in rng); k=lin[next(iter(B[g]))]
    if not L: P[g]=([],[],[]); continue
    rel=[E[piv[l]] for l in L]; S=set(L); cost={l:own[l] for l in L}; seeds,plan=min((peel({i:[m for m in r if m in cost] for i,r in enumerate(rel)},cost,a) for a in (0,.25,.5,.75,1)),key=lambda t:sum(cost[m] for m in t[0])); X=sorted({m for r in rel for m in r if m in rng}-S); P[g]=(L,seeds,plan)
    al=L+X; ii=np.concatenate([np.arange(*rng[m]) for m in al]); c=R['c'][ii]; o=np.argsort(c,kind='stable'); ii=ii[o]; c=c[o]; s=np.flatnonzero(np.r_[True,c[1:]!=c[:-1]]); Dm=np.maximum.reduceat(R['e'][ii],s,axis=0).astype('i4'); dh=Dm@FH; dm=Dm@FM; n=np.diff(np.r_[s,len(c)]); rep=np.repeat(np.arange(len(s)),n); a=np.maximum.reduceat(R['a'][ii]+dh[rep]-eH[ii],s); b=np.maximum.reduceat(R['b'][ii]+dm[rep]-eM[ii],s); lo=np.minimum.reduceat(R['v'][ii],s); slot=(a+2)*(b-lo+3); lab=[set(R['c'][rng[m][0]:rng[m][1]].tolist()) for m in al]; pos={m:i for i,m in enumerate(al)}; sl=dict(zip(c[s].tolist(),slot.tolist())); wd=dict(zip(c[s].tolist(),(1.1*(a+b-lo)+18).tolist()))
    tr=0; act=0
    for r in rel:
        cc=set()
        for m in r:
            if m in pos: cc|=lab[pos[m]]
        n=sum(m in pos for m in r); act+=n*len(cc); tr+=n*sum(sl[x]*wd[x] for x in cc)/8
    sd=set(seeds); conv=sum(rng[m][1]-rng[m][0] for m in X+list(sd)); sm=(sd|(used&S)); ST|=sm; t=TT[k]; t['labels']+=len(L); t['seeds']+=len(sd); t['stored labels']+=len(sm); t['stored functions']+=sum(rng[m][1]-rng[m][0] for m in sm); t['stored numbers']+=sum(own[m] for m in sm); t['seed numbers']+=sum(own[m] for m in sd); t['all numbers']+=sum(own[m] for m in L); t['conversions']+=conv; t['column terms']+=act; t['GB']+=tr/1e9; t['sectors']+=1
    if sum(own[m] for m in L)>C.get('print_sectors_above',300000): print(g,'seeds',len(sd),'numbers',sum(own[m] for m in sd),'of',sum(own[m] for m in L),'conversions',conv,'column terms',act,'GB %.2f'%(tr/1e9),'largest column',int(max(slot)),'slots, width about %d'%max(wd.values()))
for k in sorted(TT): print(k,{a:(round(b,2) if isinstance(b,float) else b) for a,b in TT[k].items()})
s=collections.Counter()
for t in TT.values(): s.update(t)
print('sum',{a:(round(b,2) if isinstance(b,float) else b) for a,b in s.items()}); pickle.dump((P,used,own),out('w/plan.pkl','wb'))
