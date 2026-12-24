"""exported JSON against the scan: for each class of (forest, exponent value) the summed value, mod p, at random alpha and d"""
import json,sys,subprocess,math,collections
P=(1<<61)-1; iv=lambda a:pow(a%P,P-2,P); J=json.load(open(sys.argv[1])); x=J['family'][2]
for d in (4,987654321,1234567890123):
    for z in json.loads(subprocess.run([sys.executable,'pieces_ref.py',str(d),x],capture_output=True,text=True).stdout):
        al=z['al'][:len(J['nu'])]; ev=lambda p:sum(c*math.prod(pow(a,e,P) for a,e in zip(al,m)) for m,c in p)%P
        PV=[ev(p) for p in J['P']]; AV=[ev(a[0])*iv(PV[a[1]])%P for a in J['atoms']]; A=collections.Counter(); B=collections.Counter()
        for X in J['terms']:
            v=0
            for co,m in X['num']: v+=sum(c*pow(d,k,P) for k,c in enumerate(co))*math.prod(pow(AV[a],e,P) for a,e in m)
            ph=sum(PV[a]*iv(PV[b]) for a,b in X['ex'])%P; A[(X['name'].split(':')[0],ph)]+=v*iv(PV[X['u']]**2)*iv(J['scale'])
        for f,o,v,ph,ul in z['r']: assert o==0; B[(f if f!='DA' else 'AD',ph)]+=v
        A={k:v%P for k,v in A.items() if v%P}; B={k:v%P for k,v in B.items() if v%P}; print('d',d,'terms',len(A),len(B),'equal',A==B, '' if A==B else (sorted(A)[:12],sorted(B)[:12]))
