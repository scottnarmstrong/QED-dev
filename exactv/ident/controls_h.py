import json,random,copy,io,contextlib,re,sys
import lean_h,cmp_h
random.seed(21); J=json.load(open('test_h1.json')); TOT=[0,0]
def go(nm,fn,scale=None):
    b=io.StringIO()
    with contextlib.redirect_stdout(b):
        try: ok=cmp_h.main(fn,scale); err=''
        except Exception as e: ok=False; err=type(e).__name__+' '+str(e)[:60]
    f=[l.split()[1] for l in b.getvalue().splitlines() if l.startswith('class') and 'DIFFERENT' in l]+['unknown class: '+l.split()[2] for l in b.getvalue().splitlines() if 'UNKNOWN' in l]; TOT[0]+=1; TOT[1]+=not ok; print('%-66s'%nm,'ACCEPTED' if ok else 'rejected',f,err,flush=True)
def run(nm,f,scale=None): K=copy.deepcopy(J); f(K); json.dump(K,open('ctl.json','w')); go(nm,'ctl.json',scale)
run('unchanged',lambda K:None); run('terms permuted, monomials permuted',lambda K:(random.shuffle(K['terms']),[random.shuffle(t['num']) for t in K['terms']]))
def f(K): K['terms'].append(copy.deepcopy(K['terms'][3])); K['terms'][-1]['num']=[[[-x for x in c],m] for c,m in K['terms'][-1]['num']]; K['terms'].append(copy.deepcopy(K['terms'][3]))
run('a term added and subtracted (same function)',f)
print('--- must be rejected')
for k in range(0,26,2):
    def f(K,k=k): c=random.choice(K['terms'][k]['num'])[0]; c[random.randrange(len(c))]+=1
    run('one integer +1 in '+J['terms'][k]['name'],f)
for k in (1,9,18):
    def f(K,k=k): K['terms'].pop(k)
    run('term %s missing'%J['terms'][k]['name'],f)
for k in (2,17,20):
    def f(K,k=k): K['terms'][k]['num']=[[[-x for x in c],m] for c,m in K['terms'][k]['num']]
    run('sign of '+J['terms'][k]['name'],f)
def f(K): K['terms'][0]['ex'].pop()
run('one exponent piece dropped in term 1',f)
def f(K): K['terms'][3]['ex'][1]=K['terms'][2]['ex'][1]
run('exponent of A:SK on shell (moved to class FK)',f)
def f(K): K['terms'][0]['u']=K['terms'][1]['u']
run('U of C in term 1',f)
def f(K): K['terms'][18]['u'],K['terms'][22]['u']=K['terms'][22]['u'],K['terms'][18]['u']
run('U of D and E exchanged',f)
for i in range(0,14,3):
    def f(K,i=i): K['atoms'][i][0][0][1]+=1
    run('atom %d: one coefficient of the numerator +1'%i,f)
def f(K): K['nu']=[1,1,1,4,2,3]
run('nu changed',f)
run('scale 3 demanded',lambda K:None,3)
def f(K):
    for t in K['terms']: t['num']=[[[2*x for x in c],m] for c,m in t['num']]
run('all numerators doubled, scale 2 demanded',f,2)
print('--- wrong Lean side against the correct data')
src=open('lean_h.py').read(); csrc=open('cmp_h.py').read()
import types
def lean(nm,a,b):
    assert a in src,a; m=types.ModuleType('lean_h'); exec(compile(src.replace(a,b),'lean_x','exec'),m.__dict__); old=sys.modules['lean_h']; sys.modules['lean_h']=m; c=types.ModuleType('cmp_x'); exec(compile(csrc,'cmp_x','exec'),c.__dict__); sys.modules['lean_h']=old; cmp=cmp_h.main; cmp_h.main=c.main; go(nm,'test_h1.json'); cmp_h.main=cmp
lean('Taylor step: quadratic term dropped','t=t+dl**2*h*D0**i*D3**(j+2)','t=t'); lean('Taylor step: linear term dropped','t=t-dl*D0**i*D3**(j+1)','t=t'); lean('C keeps orders <= 1 only','if 2*i+j<=2: t=t+D0','if 2*i+j<=1: t=t+D0')
lean('CD: product of leading terms (no Taylor step)','red((d-2)*momC(numD(q),e1))','(d-2)*momC(numD(q),o0)'); lean('rho dropped','w*fhF(x)+fhRho(x)','w*fhF(x)'); lean('factor d - 2 replaced by 2 in D',"'D']=(-1,{('K',fs(q)):(d-2)*numD(q)","'D']=(-1,{('K',fs(q)):2*numD(q)"); lean('E as D without the exchange','T[b]=(T[a][0],swo(T[a][1]))','T[b]=(T[a][0],T[a][1])')
import os; os.remove('ctl.json'); print('runs',TOT[0],'rejected',TOT[1])
