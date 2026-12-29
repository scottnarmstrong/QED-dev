import pickle,collections,random,statistics as st
exec(open('look.py').read().split("A=pickle")[0]); A=pickle.load(open('an.pkl','rb')); V,E,al,own=A['V'],A['E'],A['al'],A['own']; O=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/off/w/')
def colour(n,D):
    D=[x for x in {frozenset(d) for d in D} if x]; G=collections.defaultdict(set)
    for s in D:
        for a in s: G[a]|=s-{a}
    big=max(D,key=len); C=set(big)
    for a in sorted(G,key=lambda a:-len(G[a])):
        if a not in C and C<=G[a]: C.add(a)
    best=999
    for seed in range(40):
        rnd=random.Random(seed); col={a:j for j,a in enumerate(sorted(C,key=str))}; left=set(G)-C
        while left:
            a=max(left,key=lambda a:(len({col[b] for b in G[a] if b in col}),len(G[a]),rnd.random())); u={col[b] for b in G[a] if b in col}; col[a]=next(j for j in range(999) if j not in u); left.remove(a)
        best=min(best,max(col.values())+1)
    print(n,'factors',len(G),'at least',len(C),'found',best)
colour('sectors + values of each row',list(al.values())+list(V.values())); colour('the same + multiples (own sets)',list(al.values())+list(V.values())+list(E.values()))
# parts of a row by sectors, each part at most 63 factors
sec={}
for l in open(O+'P.lab'): t=l.split(None,3); sec[int(t[0])]=t[2]
lab=pickle.load(open('lab.pkl','rb')); res=[]
for l in open('rows.cl'):
    t=l.split(); i=int(t[0])
    if len(V[i])<=63: continue
    S=collections.defaultdict(set)
    for x in map(int,t[1:]):
        if x in lab: S[sec[x]]|=lab[x]
    bins=[]
    for s in sorted(S.values(),key=len,reverse=True):
        b=[b for b in bins if len(b|s)<=63]
        if b: x=min(b,key=lambda b:len(b|s)-len(b)); x|=s
        else: bins.append(set(s))
    res.append((len(bins),len(V[i]),len(S)))
print('rows above 63:',len(res),'parts',collections.Counter(x[0] for x in res))
cnt=collections.Counter()
for i in range(1220): cnt[kind(i)[0],len(V[i])>63]+=1
print(cnt)
