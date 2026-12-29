import pickle,collections
Id=pickle.load(open('Id.pkl','rb')); IT=pickle.load(open('fac.pkl','rb')); by=collections.defaultdict(list); ex={}
for k,(l,s,fs,g) in IT.items():
    d=collections.defaultdict(set); size=0
    for w,f,e in fs: d[Id[w,f]].add(e); size+=e*(1 if f[0]!='deg' else f[1])
    assert all(len(v)==1 for v in d.values()); ex[k]=d
    for c in d: by[c].append((k[0]=='R',size,k))
pk=set(); amb=[c for c in by]
for c,v in by.items():
    v.sort(); pk|={k for _,_,k in v[:3]}
L=sorted(k[1] for k in pk if k[0]=='L'); R=sorted(k[1] for k in pk if k[0]=='R'); open('vL.items','w').write(''.join('L %d\n'%i for i in L)); open('vR.items','w').write(''.join('R %d\n'%i for i in R)); print(len(L),len(R),len(by))
pickle.dump({k:{c:min(v) for c,v in ex[k].items()} for k in pk},open('vex.pkl','wb'))
N=220
open('v.pt','w').write(''.join('%d 2777\n'%(1000+379*k) for k in range(1,N+1))+''.join('987654321012345 %d\n'%(1009+379*k) for k in range(1,N+1)))
