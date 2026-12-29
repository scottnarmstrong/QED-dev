"""functions.py: FUNCTIONS.txt (the union of the closed systems of all rows, numbers from 0) and FUNCTIONS-REST.txt (the other functions of w/B1.ix, numbers continue). From funcs.py and funcsrest.py; sizes counted, systems from the settings.
number | line in B1.ix | label id | host | 11 powers | numerator v ; w (v.w)  or  v ; w ; v ; w ((v.w)^2, kind Q in B1.ix)  or  - | 1 = value on the shell | growth | position in the systems (one column for each) | number of the target or - | KEY"""
from pconf import *; import pickle
from numbound import parse
IX=[pickle.load(open(f,'rb'))['ix'] for f in C['systems']]; AQ=pickle.load(open('w/AQ.pkl','rb')); dep={}
for i,j in AQ: dep.setdefault(i,set()).add(j)
S=sorted(set().union(*IX)); SS=set(S)
for n,T in enumerate(IX+[S]): T=set(T); assert all(dep.get(i,set())<=T for i in T),('system is not closed',n)
B1=[l.split() for l in open('w/B1.ix')]; gr=[l.split()[0] for l in open('w/growth.txt')]; tg={int(a[2]):a[0] for a in (l.split() for l in open(C['targets']) if l[0]!='#')}; pos=[{x:i for i,x in enumerate(T)} for T in IX]; keys=set()
R=[x for x in range(len(B1)) if x not in SS]
for name,L,n0 in (('FUNCTIONS.txt',S,0),('FUNCTIONS-REST.txt',R,len(S))):
    o='# functions of %s; columns as in functions.py; mass 1, p^2 = -z, d = 4\n'%C['name']
    for n,x in enumerate(L):
        t=B1[x]; nu=[int(q) for q in t[6].split(',')]; assert not any(nu[11:]) and t[4] in ('0','C','Q'),('form of the function',x,t); num='-' if t[4]=='0' else ' ; '.join([' '.join(map(str,parse(q,4))) for q in t[7].split('.')]*(2 if t[4]=='Q' else 1)); assert num=='-' or num.count(';')==(3 if t[4]=='Q' else 1),('numerator',x,t)
        key='%s:%s'%(t[2],'.'.join(map(str,nu[:11])))+('' if num=='-' else ''.join('/'+y.strip().replace(' ','.') for y in num.split(';'))); assert key not in keys; keys.add(key)
        o+=' | '.join(map(str,[n0+n,x,t[0],t[2],' '.join(map(str,nu[:11])),num,t[8],gr[x]]+[p.get(x,'-') for p in pos]+[tg.get(x,'-'),key]))+'\n'
    out(name).write(o); print(name,len(L),'with numerator',sum(B1[x][4]=='C' for x in L),'with its square',sum(B1[x][4]=='Q' for x in L),'targets',sum(x in tg for x in L))
miss=set(tg)-SS-set(R); assert not miss,miss
