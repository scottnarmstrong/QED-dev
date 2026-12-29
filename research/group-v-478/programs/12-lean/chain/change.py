"""chgen.py SUB NAME SIZE [SYSF]: writes NAMEChg.lean, the blocks and the columns for the test of the change, from changes.json, sys_SUB.json and the system of all functions"""
import sys
from conf import WORK as T
from gen import *
sub,A,size=sys.argv[1],sys.argv[2],int(sys.argv[3]); SF=sys.argv[4] if len(sys.argv)>4 else TR+'sys_F.json'
F0=json.load(open(SF)); n=len(F0['cols']); E0=[P(c['e'][0]) for c in F0['cols']]; MC=[{i:P(p[0]) for i,p in c['ent']} for c in F0['cols']]      # MC[j][k] = m k j
N,E,R=system(sub); FN,S=changes(sub); AC=[{} for _ in range(N)]                                                                         # AC[k][i] = coef i k
for i in range(N):
    for k,p in R[i].items(): AC[k][i]=p
s=lambda l:','.join(map(str,l)) or '0'; ab=lambda p:sum(abs(int(x)) for x in p.coeffs()); ln=lambda p:len(p.coeffs())
SC=[{} for _ in range(n)]
for i,r in enumerate(S):
    for j,p in r.items():
        if p!=0: SC[j][i]=(int(p.denom()),p.numer())
d=[1]*n
for j in range(n):
    for q,_ in SC[j].values(): d[j]=d[j]*q//gcd(d[j],q)
W=[];PP=[];a=[{} for _ in range(N)]
for i in range(N):
    w=ONE
    for k,p in S[i].items():
        x=p.numer()*E[i]; y=E0[k]*int(p.denom()); w=lcm(w,y//x.gcd(y))
    if next(c for c in w.coeffs() if c!=0)<0: w=-w
    W.append(w); PP.append(w*E[i])
    for k,p in S[i].items():
        x,r=divmod(PP[i]*p.numer(),E0[k]*int(p.denom())); assert r==0; a[i][k]=x
pure=[i for i in range(N) if W[i].degree()==0]; rest=[i for i in range(N) if W[i].degree()>0]
cut=lambda l:[l[len(l)*t//m:len(l)*(t+1)//m] for m in [max(1,-(-len(l)//size))] for t in range(m)] if l else []
blocks=[list(range(N))] if size==0 else [pure]+cut(rest)      # SIZE: the largest block of the rows with a polynomial w
out=[]
for b in blocks:
    Bc=[1]*n; Dc=[1]*n
    loc={i:q for q,i in enumerate(b)}; af={}
    for i in b:
        for k,x in a[i].items(): af.setdefault(k,[]).append((loc[i],x))
    for j in range(n):
        t1=0; t2=0; D=1
        if j in af: t1+=d[j]*ab(E0[j])*sum(ab(x) for _,x in af[j]); D=max([D]+[ln(E0[j])+ln(x) for _,x in af[j]])
        for i,(q,p) in SC[j].items():
            if i in loc: t1+=d[j]//q*ab(p)*ab(PP[i]); t2+=d[j]//q*ab(p.derivative())*ab(PP[i]); D=max(D,ln(p)+ln(PP[i]),1+ln(PP[i]))
            for i2,c in AC[i].items():
                if i2 in loc: t2+=ab(c)*ab(W[i2])*ab(p)*(d[j]//q); D=max(D,ln(c)+ln(W[i2])+ln(p))
        for k,m in MC[j].items():
            if k in af: t2+=d[j]*ab(m)*sum(ab(x) for _,x in af[k]); D=max([D]+[ln(m)+ln(x) for _,x in af[k]])
        Bc[j]=max(Bc[j],t1.bit_length()+1,t2.bit_length()+1); Dc[j]=max(Dc[j],D)
    B=max((ab(E[i])*ab(W[i])+ab(PP[i])).bit_length() for i in b)+1; D=max(max(ln(E[i])+ln(W[i]),ln(PP[i])+1) for i in b)
    out.append((B,D,'\n'.join('%d,%d'%z for z in zip(Bc,Dc)),'\n'.join('%d;%s;%s'%(i,s(L(W[i])),s(L(PP[i]))) for i in b),'\n'.join('%d;'%k+';'.join('%d:%s'%(q,s(L(x))) for q,x in sorted(f)) for k,f in sorted(af.items()))))
    print('block',len(b),'k',len(af),'B',B,'D',D,' columns: B max',max(Bc),'mean',sum(Bc)//n,'D max',max(Dc),'mean',sum(Dc)//n,'mean size of a number in bytes',sum(x*y for x,y in zip(Bc,Dc))*len(b)//n//8)
ns='Set3Theta.%s'%A
with open(T+'%sChg.lean'%A,'w') as f:
    f.write('import ChangeText\nimport %sSmat\n\nnamespace %s\n\nopen QED.FourLoop.GroupV.Final\n\n'%(A,ns))
    f.write('chg_cols C of l.cols "%s"\n\n'%'\n'.join(map(str,d)))
    for t,(B,D,z,r,af) in enumerate(out): f.write('chg_block b%d rows %d columns %d width %d degree %d "%s" "%s" "%s"\n\n'%(t,N,n,B,D,z,r,af))
    f.write('noncomputable def T : Change.ChgData := ⟨[%s], C⟩\n\nend %s\n'%(', '.join('b%d'%t for t in range(len(out))),ns))
print('blocks',len(out))
