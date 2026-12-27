"""Tables of the limit (limtab.json); input of limit.py."""
exec(open('limco.py').read().split("for k in range(1,9): print(k,[(n.deg")[0])
import re,textwrap
ins1={};ins2={}
for k in range(1,9):
    c=Q([1]);c2=Q([1])
    for j in range(k): c=c*(-1-e-j);c2=c2*(-2-e-j)
    f=fmpq(4*factorial(k+1)**2,3*factorial(2*k+3)*factorial(k))
    ins1[k]=rf(U*c*f,Q([1])); ins2[k]=rf(-U*((1+e)*c2-c/2)*f,Q([1]))
def ser(n,d,sh,m=5):
    n=[n[i] for i in range(m)]; d=[d[i+sh] for i in range(m)]; assert d[0]!=0; q=[]
    for i in range(m): q.append((n[i]-sum((d[j]*q[i-j] for j in range(1,i+1)),fmpq(0)))/d[0])
    return Q(q)
I18=Q([-1,-3,-6,-10,-15]);I14=(Q([0,8,28,50,-5])/24,Q([0,0,0,0,fmpq(8,3)]));I13=(Q([2,fmpq(23,3),fmpq(35,2),fmpq(275,12),fmpq(-189,8)]),Q([0,0,0,0,fmpq(112,3)]))
Z1=ser(Q([-3,2]),Q([0,4,-8]),1); f3=Q([0,0,fmpq(9,32),fmpq(45,64)])
src=open('@W@/repo/QED/FourLoop/SetOneD/Num/StartTable.lean').read()
b=src[src.index('def startTable'):]; b=b[b.index('!['):b.index('/--')].replace('\n',' ')
rows=[[fmpq(*map(int,(x.strip().split(' / ')+['1'])[:2])) for x in r.split(',')] for r in re.findall(r'!\[([^\[\]]*)\]',b)]
for k in range(1,9):
    A=ser(*two[k,0],1);B=ser(*two[k,1],0);C=ser(*two[k,2],1);O=ser(*one[k],1);i1=ser(*ins1[k],0);i2=ser(*ins2[k],0)
    a=A*I18+B*I14[0]+C*I13[0]+e**2*(Z1*O+Z1*Z1*i2)+f3*i1; z=B*I14[1]+C*I13[1]
    print(k,[a[i] for i in range(4)]==[0]*4,[z[i] for i in range(4)]==[0]*4,a[4]==rows[k][0],z[4]==rows[k][1])
lit=lambda p:'['+', '.join(str(p[i]) for i in range(p.degree()+1))+']' if p!=0 else '[]'
def fmt(L):
    s=',\n'.join(L); out=[]
    for l in s.split('\n'): out+=textwrap.wrap(l,97,initial_indent='    ',subsequent_indent='      ',break_long_words=False)
    return '\n'.join(out).replace('    ','  ![',1)+']\n'
pr=lambda q:f'({lit(q[0])}, {lit(q[1])})'
o={}
z0='([], [0, 1])';z1='([], [1])'
o['two']=fmt([f'![{z0}, {z1}, {z0}]']+['!['+', '.join(pr(two[k,j]) for j in range(3))+']' for k in range(1,9)])
o['one']=fmt([z0]+[pr(one[k]) for k in range(1,9)])
o['i1']=fmt([z1]+[pr(ins1[k]) for k in range(1,9)])
o['i2']=fmt([z1]+[pr(ins2[k]) for k in range(1,9)])
import store; store.dump(o,open('limtab.json','w')); print({a:b.count('\n') for a,b in o.items()}); print(o['i1'])
