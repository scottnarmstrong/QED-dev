"""van.py STEP CERTIFICATE CUT.blk NAME MOD REST : vanishing labels in the files with number % MOD == REST of a cut. Step 1 picks the rows of these files out of the certificate; then edges2.py; step 2 counts, also the records of 32 labels if each record has one family and one set of positive lines (an upper bound for records by vanishing sector)"""
import array,sys,os,collections,glob
K=((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/kernel/k2/cut/'); C,BLK,NM,MOD,REST=sys.argv[2],sys.argv[3],sys.argv[4],int(sys.argv[5]),int(sys.argv[6]); P=2**61-1
def rows():
    s=None
    for l in open(C):
        c=l[0]
        if c=='S': w=l.split(); s=w[1]+'_'+w[2]; yield 0,s,l
        elif c=='M': w=l.split(); s=w[2]+'_'+w[3]; yield 0,s,l
        elif c in 'RV' and not l.startswith('REM'): yield 1,s,l
        elif l.startswith('LAYER'): yield 0,None,l
if sys.argv[1]=='1':
    br=array.array('I'); br.frombytes(open(BLK,'rb').read()); n=collections.Counter()
    for k,s,l in rows():
        if k: n[s]+=1
    off={}; t=0
    for x in sorted(y+'.e' for y in n): off[x[:-2]]=t; t+=n[x[:-2]]
    assert t==len(br),(t,len(br)); q=collections.defaultdict(lambda:array.array('I')); o=open(K+NM+'.part.txt','w'); m=0
    for k,s,l in rows():
        if not k: o.write(l); continue
        b=br[off[s]]; off[s]+=1
        if b%MOD==REST: o.write(l); q[s].append(b); m+=1
    o.close(); os.makedirs(K+NM+'.f',exist_ok=True)
    for s,a in q.items(): open(K+NM+'.f/'+s,'wb').write(a.tobytes())
    print('rows',t,'chosen',m,'in sectors',len(q))
else:
    S=collections.defaultdict(lambda:collections.defaultdict(int)); ent=od=0
    for s in os.listdir(K+NM+'.f'):
        f=array.array('I'); f.frombytes(open(K+NM+'.f/'+s,'rb').read()); a=array.array('Q'); a.frombytes(open(K+NM+'.e/'+s+'.e','rb').read()); i=0; r=0
        while i<len(a):
            m=a[i+1]; D=S[f[r]]; r+=1
            for j in range(i+2,i+2+2*m,2): D[a[j]]=(D[a[j]]+a[j+1])%P; od+=a[j]&1
            ent+=m; i+=2+2*m
        assert r==len(f),(s,r,len(f))
    v=[sum(1 for c,z in D.items() if z and c&1) for D in S.values()]; w=[sum(1 for c,z in D.items() if z and not c&1) for D in S.values()]
    L=set(c for D in S.values() for c,z in D.items() if z and c&1)
    print('files',len(S),'entries',ent,'of them vanishing',od,'| closing rows not vanishing',sum(w),'vanishing',sum(v),'at labels',len(L)); print('file: not vanishing, vanishing',[(b,x,y) for b,x,y in zip(S,w,v)][:6])
