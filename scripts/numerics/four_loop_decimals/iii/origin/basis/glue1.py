# reference sectors, extra labels to reduce
import pickle,itertools,collections,canon as C
TAGS='a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 g0 g1 g2 h0 h1 h2 i0 i1 i2 j0 j1 j2'.split()
loc={t:[tuple(map(int,a.split(':')[0].split(','))) for a in open(t+'.find').readline().split()[1:]] for t in TAGS}
memo={}
def can(t,l):
    if (t,l) not in memo: memo[t,l]=C.canon(t,l)
    return memo[t,l]
bysec=collections.defaultdict(lambda:collections.defaultdict(list))
for t in TAGS:
    for m in loc[t]: bysec[can(t,m)[0]][t].append(m)
ref={}
for f,d in bysec.items():
    ok=[(sum(any(x<0 for x in m) for m in ms),len(ms),t) for t,ms in d.items()]
    ref[f]=min(ok)[2]
G=[]   # global basis (family, label)
for f in sorted(ref,key=lambda f:(-len(f[0][0]),str(f))):
    for m in bysec[f][ref[f]]: G.append((ref[f],m))
def dotted(sec,n):
    s=[i for i in range(9) if sec[i]>0]
    for add in itertools.combinations_with_replacement(s,n):
        l=[1 if x>0 else 0 for x in sec]
        for a in add:l[a]+=1
        yield tuple(l)
image={}; want=collections.defaultdict(set); bad=[]
for t in TAGS:
    for m in loc[t]:
        f,d,neg=can(t,m)
        if neg: bad.append((t,m)); continue
        r=ref[f]; sec=bysec[f][r][0]
        for l in dotted(sec,sum(x-1 for x in m if x>0)):
            if can(r,l)[1]==d: image[t,m]=(r,l); want[r].add(l); break
        else: raise Exception((t,m))
for r,m in G:
    ph=int(r[1])
    if m[ph]>0: want[r].add(tuple(x+(i==ph) for i,x in enumerate(m)))
for t in TAGS:
    open(t+'.in.want','w').write(''.join(' '.join(map(str,l))+'\n' for l in sorted(want[t])))
    print(t,len(loc[t]),len(want[t]),end='; ')
print('\nglobal',len(G),'without photon',sum(m[int(r[1])]<=0 for r,m in G),'numerator masters',bad)
pickle.dump((loc,image,G,bad),open('glue.pkl','wb'))
