import pickle,collections,sys,statistics as st,random
O=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/off/w/'); P=2**61-1
IT=pickle.load(open('fac.pkl','rb')); ENT=pickle.load(open('ent.pkl','rb')) if len(sys.argv)>1 else {}
for k,v in ENT.items(): IT[('E',)+k]=v
def rat(x,B=2**29):
    r0,r1,t0,t1=P,x%P,0,1
    while r1>B: q=r0//r1; r0,r1,t0,t1=r1,r0-q*r1,t1,t0-q*t1
    return (r1,t1) if t1>0 else (-r1,-t1)
isR=lambda f:f[0]!='deg' and abs(f[0])<=100 and f[1]<=100
small=lambda f:isR(f) or (f[0]=='deg' and all(abs(rat(c)[0])<=2000 and rat(c)[1]<=2000 for c in f[2]))
occ=collections.defaultdict(dict); un=collections.Counter()
for k,(lin,s,fs,g) in IT.items():
    if g<6: un[k[0],lin]+=1; continue
    for w,f,e in fs: occ[w,f][k]=e
print('items',len(IT),'not resolved',dict(un))
# identify: small ones by themselves; the others by the items in which they occur
Id={}; mix=collections.defaultdict(list)
for (w,f),s in occ.items():
    if f==(0,1): Id[w,f]='e' if w==0 else 'z'
    elif small(f): Id[w,f]=('p%d'%w,f)
    else: mix[hash(frozenset(s)),len(s)].append((w,f))
bad=0; kinds=collections.Counter()
for k,v in mix.items():
    ws={w for w,f in v}; kinds['mixed' if len(ws)==2 else 'only d' if 0 in ws else 'only z']+=1
    for x in v: Id[x]=('m',k)
    ex={frozenset(occ[x].items()) for x in v}
    if len(ex)>1: bad+=1; print('   class with different exponents',k[1],[(w,f if f[0]!='deg' else f[1]) for w,f in v][:8],len(ex))
lone=[(k[1],[(w,f[:2]) for w,f in v]) for k,v in mix.items() if len({w for w,f in v})==1]
print('classes',dict(kinds),'pure d',sum(1 for x in Id.values() if x[0]=='p0'),'pure z',sum(1 for x in Id.values() if x[0]=='p1'),'classes with different exponents',bad,'one slice only',sorted(lone,reverse=True)[:12],len(lone))
sec0={int(l.split(None,3)[0]):l.split(None,3)[2] for l in open(O+'P.lab')}
IT2={k:frozenset(Id[w,f] for w,f,e in v[2]) for k,v in IT.items() if v[3]>=6}
lab={k[1]:v for k,v in IT2.items() if k[0]=='L'}; E={k[1]:v for k,v in IT2.items() if k[0]=='R'}; EX=collections.Counter()
L=set().union(*lab.values()); R=set().union(*E.values()) if E else set(); print('different factors: values',len(L),'rows (multipliers above)',len(R),'both',len(L|R),'new above',len(R-L))
if ENT:
    Q=collections.defaultdict(set)
    for k,v in IT2.items():
        if k[0]=='E' and k[1]<1220: Q[k[1]]|=v
    XR=list(map(int,open('XY.rows').read().split())); LA={k[1:]:v for k,v in IT2.items() if k[0]=='E' and k[1]>=1220}; un2=sum(1 for k,v in IT.items() if k[0]=='E' and v[3]<6); w=sorted(((len(v),XR[k[0]-1220],k[1]) for k,v in LA.items()),reverse=True); print('lanes of the',len(XR),'largest rows (one usual integral, all inserted values): number',len(LA),'entries without result',un2,'factors median',st.median(x[0] for x in w),'90%',w[len(w)//10][0],'most',w[:6],'above 64',sum(x[0]>64 for x in w),'rows with such a lane',len({x[1] for x in w if x[0]>64}))
    QB={XR[i]:set() for i in ()}
    U=set().union(*Q.values()); w=sorted(((len(v),i) for i,v in Q.items()),reverse=True); print('final rows: factors in all',len(U),'not in the values of labels',len(U-L),'in one row: median',st.median(x for x,_ in w),'most',w[:8],'above 64',sum(x>64 for x,_ in w)); mE=max(e for k,v in IT.items() if k[0]=='E' and v[3]>=6 for _,_,e in v[2]); print('largest exponent in a final entry',mE)
big=[(e,k,w,f) for k,v in IT.items() if v[3]>=6 for w,f,e in v[2] if e>12]; print('exponents above 12:',collections.Counter((e,k[0],sec0.get(k[1],'') if k[0]=='L' else k[1],Id[w,f][0],str(f)[:40]) for e,k,w,f in big).most_common(25))
print('largest exponents: values',max(e for k,v in IT.items() if k[0]=='L' and v[3]>=6 for _,_,e in v[2]),'rows',max([e for k,v in IT.items() if k[0]=='R' and v[3]>=6 for _,_,e in v[2]] or [0]))
sec={}; lin={}
for l in open(O+'P.lab'): t=l.split(None,3); sec[int(t[0])]=t[2]; lin[int(t[0])]=int(t[1])
own=collections.defaultdict(set)
for i,v in lab.items(): own[sec[i]]|=v
f=open(O+'P2.poly'); nl,ne,nr=map(int,f.readline().split()); al=collections.defaultdict(set); J=collections.defaultdict(set)
def rd(l):
    t=l.split(); p=1; r=[]
    for _ in range(int(t[0])): r.append(int(t[p])); p+=2+4*int(t[p+1])
    return r
for k in range(ne):
    ls=rd(f.readline()); s=sec[max(ls,key=lambda x:(lin.get(x,0),int(sec.get(x,'0:0').split(':')[0])<<12|int(sec.get(x,'0:0').split(':')[1])))]
    if max(lin.get(x,0) for x in ls)>8: continue
    for x in ls:
        if x in lab:
            al[s]|=lab[x]
            if sec[x]!=s: J[sec[x],s]|=lab[x]
for s in own: al[s]|=own[s]
def show(n,D):
    v=sorted(((len(x),k) for k,x in D.items()),reverse=True); print(n,'number',len(v),'median',st.median(x for x,_ in v),'90%',v[len(v)//10][0],'most',v[:8],'above 64',sum(x>64 for x,_ in v))
show('sector, own values',own); show('sector, with incoming values',al); show('joints: factors that pass from one sector to another',J)
print('joints into 8:1470',len([1 for a,b in J if b=='8:1470']),'pass',len(set().union(*[v for (a,b),v in J.items() if b=='8:1470'])),'; pairs where the incoming values have a factor that the own values of the sector do not have',sum(bool(v-own[b]) for (a,b),v in J.items()))
# rows
ids=[int(x) for x in open(O+'P.rows')]; path=[l.split() for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/basis/path884.ix'))]; fs={int(t[0]):t[2]+':'+t[3] for t in path}
def host(i): x=ids[i]; return fs.get(x) or (fs[int(path[x-500000][0])] if 500000<=x<500000+len(path) else 'relation')
CL={}
for l in open('rows.cl'):
    t=l.split(); CL[int(t[0])]=[int(x) for x in t[1:]]
print('rows',len(CL),'with a part above nine lines',len(E),'labels left in a row: median',st.median(len(v) for v in CL.values()),'most',max(len(v) for v in CL.values()),'values of',len({x for v in CL.values() for x in v}),'labels')
V={i:set().union(*[lab.get(x,frozenset()) for x in v]) for i,v in CL.items()}; Ei={i:E.get(i,frozenset()) for i in CL}; T={i:V[i]|Ei[i] for i in CL}
show('row, multiple and coefficients',Ei); show('row, values of its labels',V); show('row, both',T)
if ENT:
    print('final rows with everything: final value + multiple, above 64:',sum(len(Q.get(i,set())|Ei[i])>64 for i in CL),'most',max(len(Q.get(i,set())|Ei[i]) for i in CL)); LL={}
    for (r,c),v in LA.items(): LL[XR[r-1220],c]=v
    print('lane + multiple: most',max(len(v|Ei[r]) for (r,c),v in LL.items()),'above 64',sum(len(v|Ei[r])>64 for (r,c),v in LL.items()))

S={i:{sec[x] for x in v if x in lab} for i,v in CL.items()}; print('sectors in a row: median',st.median(len(x) for x in S.values()),'most',max(len(x) for x in S.values()))
G=collections.defaultdict(set); GE=collections.defaultdict(set); US=collections.defaultdict(set)
for i in CL:
    G[host(i)]|=T[i]; GE[host(i)]|=Ei[i]
    for s in S[i]: US[s]|=Ei[i]
show('rows by the sector of their function, both',G); show('  the same, multiples only',GE); show('sector values + multiples of the rows that use them',{s:al[s]|US[s] for s in al})
for s in ('8:1470','8:990','1:1973'): print(s,'own',len(own[s]),'with incoming',len(al[s]),'multiples of own rows',len(GE.get(s,())),'own rows with everything',len(G.get(s,())),'rows that use the sector',sum(s in x for x in S.values()),'their multiples',len(US.get(s,())),'together',len(al[s]|US.get(s,set())),'own list + multiples of own rows',len(al[s]|GE.get(s,set())))
def colour(n,D):
    A=collections.defaultdict(set)
    for s in D:
        for a in s: A[a]|=s-{a}
    big=max(D,key=len); C=set(big)
    for a in sorted(A,key=lambda a:-len(A[a])):
        if a not in C and C<=A[a]: C.add(a)
    best=None
    for seed in range(60):
        rnd=random.Random(seed); col={a:j for j,a in enumerate(sorted(C,key=str))}; left=set(A)-C
        while left:
            a=max(left,key=lambda a:(len({col[b] for b in A[a] if b in col}),len(A[a]),rnd.random())); u={col[b] for b in A[a] if b in col}; col[a]=next(j for j in range(999) if j not in u); left.remove(a)
        m=max(col.values())+1
        if best is None or m<best: best=m
    print('one number per factor,',n,': factors',len(A),'at least',len(C),'found',best)
colour('each sector with incoming',list(al.values())); colour('+ multiples of each row',list(al.values())+list(Ei.values())); colour('+ values and multiple of each row together',list(al.values())+list(T.values()))
if ENT: colour('sectors, multiples, final rows',list(al.values())+list(Ei.values())+[frozenset(x) for x in Q.values()])
pickle.dump(dict(own=dict(own),al=dict(al),J=dict(J),V=V,E=Ei,T=T),open('an.pkl','wb'))
