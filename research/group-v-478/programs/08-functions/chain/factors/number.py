"""number.py: one numbering of all factors for all sectors and all multiples -> NUMBERING.json"""
import json,pickle,math,hashlib
exec(open('col.py').read().split("colour('sectors + values")[0]); A=pickle.load(open('an2.pkl','rb')); V,E,al,own=A['V'],A['E'],A['al'],A['own']
q=pickle.load(open('cls2.pkl','rb')); J=A['J']; strong={b:set(v) for b,v in al.items()}
for (a,b),v in J.items(): strong[b]|=own[a]
def ez(p):  # h=e/2, M=1/z -> integers, no common divisor
    a=max(i for i,_ in p); b=max(j for _,j in p); r={(i,b-j):c*2**(a-i) for (i,j),c in p.items()}; g=math.gcd(*r.values()); lead=r[min(r)]; return tuple(sorted((i,j,c//g*(1 if lead>0 else -1)) for (i,j),c in r.items()))
pol={c:ez(p) for c,p in q.items()}; pol['z']=((0,1,1),); pol['e']=((1,0,1),); assert len(set(pol.values()))==len(pol)
key=lambda c:pol[c]
def attempt(T,tries):
    S={b:(v if len(v)<=T else al[b]) for b,v in strong.items()}
    D=[frozenset(x) for x in {frozenset(s)|{'z','e'} for s in list(S.values())+list(E.values())}]; G=collections.defaultdict(set)
    for s in D:
        for a in s: G[a]|=s-{a}
    big=set(max(D,key=lambda s:(len(s),sorted(map(key,s)))))
    for a in sorted(G,key=lambda a:(-len(G[a]),key(a))):
        if a not in big and big<=G[a]: big.add(a)
    best=None
    for seed in range(tries):
        rnd=random.Random(seed); col={a:j for j,a in enumerate(sorted(big,key=key))}; left=set(G)-big
        while left:
            a=max(sorted(left,key=key),key=lambda a:(len({col[b] for b in G[a] if b in col}),len(G[a]),rnd.random())); u={col[b] for b in G[a] if b in col}; col[a]=next(j for j in range(999) if j not in u); left.remove(a)
        m=max(col.values())+1
        if best is None or m<best[0]: best=(m,seed,col)
        if m<=62: break
    return S,G,len(big),best
for T in range(62,0,-1):
    S,G,lb,best=attempt(T,40 if T>45 else 100)
    if T%1==0: print('all factors of the predecessors in lists up to',T,'at least',lb,'found',best[0],flush=True)
    if best[0]<=62: break
exc=[b for b in S if S[b]!=strong[b]]; print('sectors whose list does not hold all factors of the sectors they take from',len(exc),exc)
free=[n for n in range(62) if n not in (0,20)]; pm={best[2]['z']:0,best[2]['e']:20}
for j in range(62):
    if j not in pm: pm[j]=free.pop(0)
num={a:pm[j] for a,j in best[2].items()}; assert all(num[a]!=num[b] for a in G for b in G[a])
nv=set().union(*al.values()); order=['z','e']+sorted((c for c in pol if c not in('z','e')),key=lambda c:(c not in nv,sum(i for i,_,_ in pol[c]) and max(i for i,_,_ in pol[c]),max(j for _,j,_ in pol[c]),len(pol[c]),pol[c])); idx={c:i for i,c in enumerate(order)}
r=json.load(open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/set3/path/table/el/rowfac.json'))); norm=lambda p:tuple(sorted((i,j,c*(1 if sorted(p)[0][2]>0 else -1)) for i,j,c in p)); s3={norm([tuple(x) for x in p]):int(k) for k,p in r.items()}
F=[dict(index=idx[c],place=num[c],polynomial=[list(x) for x in pol[c]],in_values=c in nv,set3_row_number=s3.get(norm(pol[c]))) for c in order]
F.append(dict(index=len(F),place=62,polynomial=[[0,1,1]],in_values=True,second_z=True,set3_row_number=None))
F.append(dict(index=len(F),place=None,polynomial=[[0,0,1]],in_values=False,one=True,set3_row_number=None))
ls={}
for b in sorted(S,key=lambda s:tuple(map(int,s.split(':')))): ls[b]={str(num[c]):idx[c] for c in sorted(set(S[b])|{'z','e'},key=lambda c:num[c])}; ls[b]['62']=len(F)-2; assert len(ls[b])<=63
own_={b:sorted(idx[c] for c in own[b]) for b in own}
out=dict(note='Factors of the denominators on the common path. polynomial = list of [power of e, power of z, integer], e = d-4. index = number in the table A of all factors; place = number of the place (0..62) in every list. z has the places 0 and 62, e has 20; place 63 is free. A place not named in lists[sector] is free there and takes the last factor, 1. lists[sector] = {place: index}. own[sector] = indices in the values of the sector.',path884_sha256=hashlib.sha256(open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/basis/path884.ix'),'rb').read()).hexdigest(),factors=F,lists=ls,own=own_,joints_with_selected_values=exc,rows_multiples={str(i):sorted(idx[c] for c in v) for i,v in E.items() if v})
open('NUMBERING.json','w').write(json.dumps(out,separators=(',',':')).replace('},{"index"','},\n{"index"')); print('factors with the second z',len(F),'known in the rows of set 3',sum(f['set3_row_number'] is not None for f in F),'largest list',max(map(len,ls.values())),'largest coefficient',max(abs(x[2]) for f in F for x in f['polynomial']))
