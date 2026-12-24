import json,subprocess,sys,random,copy,os
F='../at/f3g.json'; J=json.load(open(F)); random.seed(7); an=J['atomnames']
def run(nm,f):
    K=copy.deepcopy(J); f(K); json.dump(K,open('ctl.json','w')); r=subprocess.run([sys.executable,'ident.py','ctl.json'],capture_output=True,text=True); fails=[l.split(' sign')[0] for l in r.stdout.splitlines() if l.startswith('forest') and 'False' in l]
    print('%-55s'%nm,'rejected' if r.returncode else 'ACCEPTED',fails,r.stderr.strip().splitlines()[-1:] if r.stderr else '')
run('unchanged',lambda K:None)
for t in range(10):
    def f(K,t=t): m=random.choice(K['terms'][t]['num']); i=random.randrange(len(m[0])); m[0][i]+=1
    run('one integer +1 in term '+J['terms'][t]['name'],f)
for t in (0,1,4,6):
    def f(K,t=t): K['terms'][t]['ex'].pop()
    run('one exponent piece dropped in '+J['terms'][t]['name'],f)
def f(K): K['terms'][3]['u']=K['terms'][0]['u']
run('wrong U in A',f)
def f(K): K['terms'][8]['num']=[[[-c for c in m[0]],m[1]] for m in K['terms'][8]['num']]
run('sign of D',f)
for nm in random.sample(an,8):
    def f(K,nm=nm): K['atoms'][an.index(nm)][0][0][1]+=1
    run('numerator of atom %s, one coefficient +1'%nm,f)
os.remove('ctl.json')
used={a for t in J['terms'] for m in t['num'] for a,k in m[1]}; print('atoms never used:',[an[i] for i in range(len(an)) if i not in used])
# symmetry of the data of term 1 under 0<->1, 3<->6
sw=dict(r00='r11',r11='r00',r01='r01',r02='r12',r12='r02',r22='r22',m2='m2',u0='u1',u1='u0'); 
D={}
for c,m in J['terms'][0]['num']: D[tuple(sorted((an[a],k) for a,k in m))]=c
def mir(m):
    s=1; r=[]
    for a,k in m:
        if a=='m0': r.append(('m1',k)); s*=(-1)**k
        elif a=='m1': r.append(('m0',k)); s*=(-1)**k
        else: r.append((sw[a],k))
    return tuple(sorted(r)),s
print('data of term 1 symmetric (m0 <-> -m1):',all(D.get(mir(m)[0])==[mir(m)[1]*x for x in c] for m,c in D.items()))
