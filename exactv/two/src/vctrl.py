"""controls for (V): alter the JSON, run at/check.py unchanged. usage: vctrl.py file.json N"""
import json,sys,random,subprocess,os,tempfile
H=os.path.dirname(os.path.abspath(__file__)); J=json.load(open(sys.argv[1])); N=int(sys.argv[2]); rnd=random.Random(7); out={}
def ok(K):
    with tempfile.NamedTemporaryFile('w',suffix='.json',dir=H+'/..',delete=False) as f: json.dump(K,f)
    o=subprocess.run([sys.executable,H+'/../../at/check.py',f.name],capture_output=True,text=True).stdout; os.unlink(f.name); return 'ALL CHECKS PASS' in o
cp=lambda:json.loads(json.dumps(J)); assert ok(J)
for i,x in enumerate(J['terms']):
    r=[]
    for f in (0,2,-1):
        K=cp(); 
        for m in K['terms'][i]['num']: m[0]=[f*c for c in m[0]]
        r.append('kept' if ok(K) else 'found')
    print('  term',x['name'],'times 0, 2, -1:',*r)
from info import orders,flat
def crit(i,j): return any(orders(r,J['terms'][i])[j]==0 for r in J['rays'] if not flat(r,J['terms'][i]))
for k in range(N):
    K=cp(); i=rnd.randrange(len(J['terms'])); x=K['terms'][i]; j=rnd.randrange(len(x['num'])); m=x['num'][j]; kind=('coefficient +1','sign','left out','atom exponent +1')[k%4]
    if kind=='coefficient +1': m[0][rnd.randrange(len(m[0]))]+=1
    elif kind=='sign': m[0]=[-c for c in m[0]]
    elif kind=='left out': x['num'].pop(j)
    elif m[1]: rnd.choice(m[1])[1]+=1
    else: continue
    z=out.setdefault((kind,'monomial of order 0 on some ray' if crit(i,j) else 'monomial of order > 0 on all rays'),[0,0]); z[1]+=1; z[0]+=not ok(K)
for k,v in sorted(out.items()): print('  ',*k,': found %d of %d'%tuple(v))
