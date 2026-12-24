"""critical rays, margins delta(r) of margOK, radius.  usage: info.py file.json"""
import json,sys
from fractions import Fraction as Fr
J=json.load(open(sys.argv[1])); X=J['terms']; T=J['atoms']; nu=J['nu']; dot=lambda a,b:sum(x*y for x,y in zip(a,b))
flat=lambda r,x:any(r['oP'][a]<r['oP'][b] for a,b in x['ex'])
def orders(r,x): b=dot(nu,r['v'])-2*r['oP'][x['u']]; return [b+sum(k*(r['oN'][a]-r['oP'][T[a][1]]) for a,k in m) for _,m in x['num']]
print(J['family'],'nu',nu,'scale',J['scale'],'monomials',sum(len(x['num']) for x in X))
lo=min(min(orders(r,x)) for r in J['rays'] for x in X if not flat(r,x)); print('smallest order of a non-flat monomial:',lo)
for q in (Fr(1,10),Fr(1,8),Fr(1,5),Fr(1,4),Fr(3,10),Fr(1,3)):
    d=min(((1-q*abs(r['oP'][x['u']])/2)/sum(map(abs,r['v'])),r['v'],r['oP'][x['u']]) for r in J['rays'] for x in X if not flat(r,x)); print('  |d-4| <=',q,': delta =',d[0],'at',d[1],'kappa',d[2])
for r in J['rays']:
    c=[]
    for k in r['cls']:
        z=[(X[i]['name'],sum(o==0 for o in orders(r,X[i]))) for i in k]
        if any(n for _,n in z): c.append('['+' '.join('%s:%d'%y for y in z)+']')
    if c: print('  ',tuple(r['v']),' '.join(c),'| orders>0:',' '.join(X[k[0]]['name'] if len(k)==1 else str([X[i]['name'] for i in k]) for k in r['cls'] if all(min(orders(r,X[i]))>0 for i in k)))
