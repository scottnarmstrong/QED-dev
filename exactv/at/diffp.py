import json,sys,subprocess,math,collections
P=(1<<61)-1; iv=lambda a:pow(a%P,P-2,P); J=json.load(open(sys.argv[1])); x=J['family'][2]
z=json.loads(subprocess.run([sys.executable,'pieces_ref.py','987654321',x],capture_output=True,text=True).stdout)[0]; d=987654321
al=z['al'][:len(J['nu'])]; ev=lambda p:sum(c*math.prod(pow(a,e,P) for a,e in zip(al,m)) for m,c in p)%P
PV=[ev(p) for p in J['P']]; AV=[ev(a[0])*iv(PV[a[1]])%P for a in J['atoms']]; A=collections.Counter(); B=collections.Counter(); N={}
for X in J['terms']:
    v=0
    for co,m in X['num']: v+=sum(c*pow(d,k,P) for k,c in enumerate(co))*math.prod(pow(AV[a],e,P) for a,e in m)
    k=(X['name'].split(':')[0],sum(PV[a]*iv(PV[b]) for a,b in X['ex'])%P); A[k]+=v*iv(PV[X['u']]**2)*iv(J['scale']); N.setdefault(k,[]).append(X['name'])
for f,o,v,ph,ul in z['r']: B[(f,ph)]+=v
for k in set(A)|set(B):
    if (A[k]-B[k])%P: print('differs',k,N.get(k),'ratio',next((f'{a}/{b}' for b in range(1,65) for a in range(-64,65) if (A[k]*b-a*B[k])%P==0),'none'),'zero in',[n for n,q in (('mine',A[k]%P),('scan',B[k]%P)) if not q])
