"""test data in the SetEThmRDefs format from the Lean side: (1) block atoms, one term per Lean piece, as json; (2) as a Lean file, one term per class, term 1 in the means and covariances of the graph (r_ij, y_i), class FF split at random, scale 2;
(3) other atoms (delta_i as atoms, 1 - y as atom) and nu shifted.  Integer coefficients."""
from cmp_h import *; import random,json,math
random.seed(4)
S1,S2=a[1]+a[4],a[2]+a[5]
def Ucl(m):
    u=(a[0]+a[3])*S1*S2
    if m[0]=='K': u=u+a[1]*a[4]*S2
    if m[1]=='K': u=u+a[2]*a[5]*S1
    return u
class W:
    """writer"""
    def __init__(s): s.P=[];s.at=[];s.pk={};s.ak={};s.tm=[]
    def p(s,q):
        k=str(q)
        if k not in s.pk: s.pk[k]=len(s.P); s.P.append([[list(map(int,e)),int(c.p)] for e,c in q.to_dict().items()])
        return s.pk[k]
    def atom(s,n,q):
        k=(str(n),s.p(q))
        if k not in s.ak: s.ak[k]=len(s.at); s.at.append([[[list(map(int,e)),int(c.p)] for e,c in n.to_dict().items()],s.p(q)])
        return s.ak[k]
    def out(s,nu,scale): return dict(P=s.P,atoms=s.at,nu=nu,terms=s.tm,scale=scale)
def exps(w,m):
    b=[1,1]; r=[]; uo=(a[0]+a[3]) if m[0]!='K' and m[1]!='K' else (a[0]+a[3])*S1+a[1]*a[4] if m[1]!='K' else (a[0]+a[3])*S2+a[2]*a[5] if m[0]!='K' else Ucl(m)
    s_=dict(KK=S1*S2,KF=S1,KS=S1,FK=S2,SK=S2).get(''.join(m),A1); bn=a[3]*s_+(a[1]*a[4]*(S2 if m[1]=='K' else 1) if m[0]=='K' else 0)+(a[2]*a[5]*(S1 if m[0]=='K' else 1) if m[1]=='K' else 0)
    r.append((w.p(bn**2),w.p(uo*s_))); r.append((w.p(a[4]**2),w.p(S1)) if m[0]!='S' else (w.p(a[1]),w.p(A1))); r.append((w.p(a[5]**2),w.p(S2)) if m[1]!='S' else (w.p(a[2]),w.p(A1)))
    return r,uo,s_,bn
def blk(w,m,Q,alt=False):
    """numerator of a B-ring polynomial in block atoms"""
    ex,uo,s_,bn=exps(w,m); A_=[w.atom(A1,S1),w.atom(a[4],S1),w.atom(A1,S2),w.atom(a[5],S2),w.atom(s_,uo),w.atom(bn,uo),w.atom(a[1]*a[4],S1),w.atom(a[2]*a[5],S2)]
    if alt: Q=Q.compose(Bw1,Bx1,Bw2,Bx2,Br,1-By,Be1,Be2,Bd,ctx=B); A_[5]=w.atom(a[0]*s_,uo)
    g={}
    for e,c in Q.to_dict().items(): e=tuple(map(int,e)); g.setdefault(e[:8],{})[e[8]]=c
    lcm=1
    for v in g.values():
        for c in v.values(): lcm=lcm*int(c.q)//math.gcd(lcm,int(c.q))
    return ex,[[[int((v.get(i,fmpq(0))*lcm).p) for i in range(max(v)+1)],[[A_[i],k] for i,k in enumerate(e) if k]] for e,v in g.items()],lcm
def add(w,m,Q,scale,name,alt=False):
    ex,num,l=blk(w,m,Q*scale,alt); assert l==1,('scale too small',l); w.tm.append(dict(u=w.p(Ucl(m)),ex=[list(e) for e in ex],num=num,name=name))
T=lean_terms(); SC=1
for n,(sg,o) in T.items():
    for m,P in o.items():
        for c in mean(P).coeffs(): SC=SC*int(c.q)//math.gcd(SC,int(c.q))
print('smallest scale with integer coefficients in block atoms:',SC)
w=W()
for n,(sg,o) in T.items():
    if n in('AD','CAD','BE','CBE'): continue
    for m,P in o.items():
        if P!=0: add(w,m,sg*mean(P),SC,n+':'+''.join(m))
json.dump(w.out(NU,SC),open('test_h1.json','w')); print('test 1: terms',len(w.tm),'atoms',len(w.at),'P',len(w.P))
# test 2
import lnum_h; from lnum_h import hLine,hExt
w=W(); N=lnum_h.load_h(); mt=[[sum((hLine[i][r]*hLine[i][s]*a[i] for i in range(6)),A0) for s in range(3)] for r in range(3)]; vc=[sum((hExt[i]*hLine[i][r]*a[i] for i in range(6)),A0) for r in range(3)]
cf=lambda i,j:mt[(i+1)%3][(j+1)%3]*mt[(i+2)%3][(j+2)%3]-mt[(i+1)%3][(j+2)%3]*mt[(i+2)%3][(j+1)%3]; U=sum((mt[0][j]*cf(0,j) for j in range(3)),A0); assert U==Ucl(('K','K'))
pt=[sum((cf(k,j)*vc[k] for k in range(3)),A0) for j in range(3)]+[cf(k,j) for j,k in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))]; sgn=[]; at=[]
for q in pt:
    s=1 if all(c>0 for c in q.to_dict().values()) else -1; at.append((s,w.atom(q*s,U))); sgn.append(s)
g={}
for e,c in N.to_dict().items(): e=tuple(map(int,e)); g.setdefault(e[:9],{})[e[9]]=int(c.p)
S=2*SC; num=[]
for e,v in g.items():
    s=1
    for i,k in enumerate(e): s*=sgn[i]**k
    f=fmpq(S*s,2**sum(e[3:])); assert f.q==1 or all((f*c).q==1 for c in v.values()); num.append([[int((f*v.get(i,0)).p) for i in range(max(v)+1)],[[at[i][1],k] for i,k in enumerate(e) if k]])
w.tm.append(dict(u=w.p(U),ex=[[w.p(sum((vc[j]*pt[j] for j in range(3)),A0)),w.p(U)]],num=num,name='1'))
for m,P in total(T).items():
    if m==('K','K'): continue
    Q=mean(P)
    if m==('F','F'):
        D1={e:c for e,c in Q.to_dict().items() if random.random()<.5}; Q1=B.from_dict(D1); add(w,m,Q1,S,'FF part 1'); add(w,m,Q-Q1,S,'FF part 2',True)
    else: add(w,m,Q,S,''.join(m))
J=w.out(NU,S); print('test 2: terms',len(J['terms']),'atoms',len(J['atoms']),'P',len(J['P']),'scale',S)
def lean(J):
    f=lambda p:'['+', '.join('(%s, %d)'%(e,c) for e,c in p)+']'
    return 'def data : Data := ⟨\n  ['+',\n  '.join(map(f,J['P']))+'],\n  ['+',\n  '.join('(%s, %d)'%(f(p),q) for p,q in J['atoms'])+'],\n  %s,\n  ['%J['nu']+',\n  '.join('⟨%d, [%s], [%s]⟩'%(t['u'],', '.join('(%d, %d)'%tuple(e) for e in t['ex']),', '.join('(%s, [%s])'%(c,', '.join('(%d, %d)'%tuple(z) for z in mo)) for c,mo in t['num'])) for t in J['terms'])+']⟩\n'
open('test_h2.lean','w').write(lean(J))
# test 3: nu = (1,1,1,3,2,2), a factor a3 carried by an atom
J3=json.load(open('test_h1.json')); J3['nu']=[1,1,1,3,2,2]; one_=next(i for i,p in enumerate(J3['P']) if p==[[[0]*6,1]]); J3['atoms'].append([[[[0,0,0,1,0,0],1]],one_]); k=len(J3['atoms'])-1
for t in J3['terms']: t['num']=[[c,m+[[k,1]]] for c,m in t['num']]
json.dump(J3,open('test_h3.json','w'))
