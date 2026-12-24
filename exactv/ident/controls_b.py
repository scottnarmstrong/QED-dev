import json,subprocess,sys,random,copy,os
F='../at/f3b.json'; J=json.load(open(F)); random.seed(13); an=J['atomnames']; TOT=[0,0]
def go(nm,prog,arg):
    r=subprocess.run([sys.executable,prog]+arg,capture_output=True,text=True); fails=[l.split(' sign')[0].strip() for l in r.stdout.splitlines() if l.startswith('term') and 'False}' in l or l.startswith('term') and "': False" in l]; TOT[0]+=1; TOT[1]+=bool(r.returncode)
    print('%-58s'%nm,'rejected' if r.returncode else 'ACCEPTED',fails,r.stderr.strip().splitlines()[-1:] if r.stderr else '',flush=True)
def run(nm,f): K=copy.deepcopy(J); f(K); json.dump(K,open('ctl.json','w')); go(nm,'ident_b.py',['ctl.json'])
run('unchanged',lambda K:None)
for t in range(20):
    def f(K,t=t): m=random.choice(K['terms'][t]['num']); m[0][random.randrange(len(m[0]))]+=1
    run('data: one integer +1 in term '+J['terms'][t]['name'],f)
    def f(K,t=t): K['terms'][t]['ex'].pop()
    run('data: one exponent piece dropped in '+J['terms'][t]['name'],f)
def f(K): K['terms'][3]['u']=K['terms'][2]['u']
run('data: U of B in A',f)
def f(K): K['terms'][12]['num']=[[[-c for c in m[0]],m[1]] for m in K['terms'][12]['num']]
run('data: sign of E',f)
for nm in random.sample(an,8):
    def f(K,nm=nm): K['atoms'][an.index(nm)][0][0][1]+=1
    run('data: numerator of atom %s, one coefficient +1'%nm,f)
src=open('ident_b.py').read()
for nm,a,b in (('Lean side: E before D in DE','de=opE(D)','de=opD(opE(b))'),('Lean side: d w dropped in the row of E','(2*z-z**2+D_*w)','(2*z-z**2)'),('Lean side: rho dropped','INS[S]*(shF+R_)','INS[S]*shF'),('Lean side: scale of D 1/8','d=fmpq(1,16)','d=fmpq(1,8)'),('Lean side: insertion of B dropped',"if S in ('p','d','de')","if S in ('p','d','de','b')"),('Lean side: line 6 keeps k2 in A','rho=(not b) and','rho=')):
    assert a in src; open('ctl.py','w').write(src.replace(a,b)); go(nm,'ctl.py',[])
os.remove('ctl.json'); os.remove('ctl.py'); print('runs',TOT[0],'rejected',TOT[1])
