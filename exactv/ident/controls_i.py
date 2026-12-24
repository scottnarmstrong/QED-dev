import json,subprocess,sys,random,copy,os
F='../at/f3i.json'; J=json.load(open(F)); random.seed(11); an=J['atomnames']; TOT=[0,0]
def go(nm,prog,arg):
    r=subprocess.run([sys.executable,prog]+arg,capture_output=True,text=True); fails=[l.split(' sign')[0] for l in r.stdout.splitlines() if l.startswith('term') and 'False' in l]; TOT[0]+=1; TOT[1]+=bool(r.returncode)
    print('%-58s'%nm,'rejected' if r.returncode else 'ACCEPTED',fails,r.stderr.strip().splitlines()[-1:] if r.stderr else '',flush=True)
def run(nm,f): K=copy.deepcopy(J); f(K); json.dump(K,open('ctl.json','w')); go(nm,'ident_i.py',['ctl.json'])
run('unchanged',lambda K:None)
for t in range(12):
    def f(K,t=t): m=random.choice(K['terms'][t]['num']); m[0][random.randrange(len(m[0]))]+=1
    run('data: one integer +1 in term '+J['terms'][t]['name'],f)
    def f(K,t=t): K['terms'][t]['ex'].pop()
    run('data: one exponent piece dropped in '+J['terms'][t]['name'],f)
def f(K): K['terms'][2]['u']=K['terms'][3]['u']
run('data: U of B in A',f)
def f(K): K['terms'][9]['num']=[[[-c for c in m[0]],m[1]] for m in K['terms'][9]['num']]
run('data: sign of BC',f)
for nm in random.sample(an,8):
    def f(K,nm=nm): K['atoms'][an.index(nm)][0][0][1]+=1
    run('data: numerator of atom %s, one coefficient +1'%nm,f)
src=open('ident_i.py').read()
for nm,a,b in (('Lean side: shift without the factor 1 - s1','pp[1]*(1-s),pp[2]*(1-s),pp[3]','pp[1],pp[2],pp[3]'),('Lean side: C without the derivative in s2','-pp[1]*sub(T_.derivative(1),sp)',''),('Lean side: d c11 dropped in E[D3]','(2*s-s**2+D_*g*h)*h','(2*s-s**2)*h'),('Lean side: line 6 of A = k13 instead of k3','row(k12,k3,k3)','row(k12,k3,k13)')):
    assert a in src; open('ctl.py','w').write(src.replace(a,b)); go(nm,'ctl.py',[])
os.remove('ctl.json'); os.remove('ctl.py'); print('runs',TOT[0],'rejected',TOT[1])
d1={tuple(sorted((an[a],k) for a,k in m)):c for c,m in J['terms'][0]['num']}; sw=dict(t0='t0',t1='t2',t2='t1',t3='t5',t5='t3',t4='t4',t6='t6',t7='t8',t8='t7')
print('data of term 1 symmetric under k2<->k3:',all(d1.get(tuple(sorted((sw[a],k) for a,k in m)))==c for m,c in d1.items()))
