import json
J=json.load(open('../at/f3g.json'))
print({k:(v if k in('family','scale','nu') else len(v)) for k,v in J.items()})
f=lambda p:' + '.join(f"{c}*"+''.join('a%d^%d '%(i,k) if k>1 else 'a%d '%i for i,k in enumerate(e) if k) for e,c in p)
for i,(p,n) in enumerate(zip(J['P'],J['Pnames'])): print('P',i,n,len(p),f(p)[:260])
for i,(a,n) in enumerate(zip(J['atoms'],J['atomnames'])): print('atom',i,n,'/',J['Pnames'][a[1]],len(a[0]),f(a[0])[:200])
for i,T in enumerate(J['terms']):
    us=sorted({a for m in T['num'] for a,k in m[1]})
    print('T',i,T['name'],'U',J['Pnames'][T['u']],'ex',[(J['Pnames'][a],J['Pnames'][b]) for a,b in T['ex']],'mon',len(T['num']),'atoms',[J['atomnames'][a] for a in us])
    if len(T['num'])<=10: print('    ',[(c,[(J['atomnames'][a],k) for a,k in m]) for c,m in T['num']])
