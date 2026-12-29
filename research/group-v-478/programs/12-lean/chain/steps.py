"""lean.py SUB NAME SPLIT: writes NAMEData.lean (rows, steps, S) and NAMECheck.lean from data/rows_NAME.pkl. SPLIT = the places n1,n2,... where the list of the steps, ordered by the size of their numbers, is cut into groups"""
import sys,pickle
from conf import WORK as T, NF
from gen import *
sub,A=sys.argv[1:3]
N,E,R=system(sub); F,S=changes(sub); D=pickle.load(open(T+'rows_%s.pkl'%A,'rb')); rows,steps=D['rows'],D['steps']; COL=[{} for _ in range(N)]
for i in range(N):
    for j,m in R[i].items(): COL[j][i]=m
s=lambda l:','.join(map(str,l)) or '0'; ab=lambda l:sum(abs(int(x)) for x in l)
Sd=[]                                                                      # S: (i, den, num)
for r in S: Sd.append([(i,int(p.denom()),L(p.numer())) for i,p in sorted(r.items()) if p!=0])
def lcmi(a,b): return a*b//gcd(a,b)
rt=[]; Bb=Db=0
for i,k,l,r in rows:
    d=0
    if k==0:
        d=1
        for j in r:
            for _,q,_ in Sd[j]: d=lcmi(d,q)
        a=ab(l)*d+sum(d//q*ab(g)*ab(p) for j,g in r.items() for _,q,p in Sd[j]); Bb=max(Bb,a.bit_length()+1); Db=max([Db,len(l)+1]+[len(g)+len(p) for j,g in r.items() for _,q,p in Sd[j]])
    rt.append(';'.join(['%d,%d,%d,%d'%(i,k,d,0) if k==0 else 'STEP%d'%len(rt),s(l)]+['%d:%s'%(j,s(p)) for j,p in sorted(r.items())]))
def sizes(st):
    """the sizes B, D for the leading polynomials and for each column"""
    Ut={}; W={}; G={}
    for a,b,U,Wq,g,cof in st: Ut.setdefault(a,[]).append(U); W.setdefault(a,[]).append(Wq); G.setdefault(b,[]).append(g)
    cf=[[] for _ in range(N)]
    for q in st:
        for j,p in q[5].items(): cf[j].append(p)
    def size(*cs):
        B=0; D_=1
        for c in cs:
            c=[(m,f) for m,f in c if f]; B=max(B,sum(ab(m)*sum(ab(p) for p in f) for m,f in c).bit_length()+1); D_=max([D_]+[len(m)+max(1,len(p)) for m,f in c for p in f])
        return B,D_
    th=lambda l:[n*c for n,c in enumerate(l)]; z=[]
    for j in range(N):
        t1=[(L(E[j]),cf[j])]; t2=[(L(m),cf[i]) for i,m in COL[j].items()]
        for t in set(Ut)|set(G):
            r=rows[t][3]
            if j in r: t1.append((r[j],[[0]+u for u in Ut.get(t,[])])); t2+=[(th(r[j]),Ut.get(t,[])),(r[j],W.get(t,[])),(r[j],G.get(t,[]))]
        z.append(size(t1,t2))
    return size(*[c for a,b,U,Wq,g,cof in st for c in ([(rows[a][2],[U]),(rows[b][2],[g])],[(rows[a][2],[Wq]),(th(rows[a][2]),[U])])]),z
def classes(z,m):
    """at most m different sizes: the columns in the order of B*D, cut so that the sum of the sizes is smallest. Equal sizes let the kernel use the values of the cofactors again"""
    o=sorted(range(N),key=lambda j:z[j][0]*z[j][1]); t=[(0,[0])]+[None]*N; best=[[None]*(m+1) for _ in range(N+1)]; best[0]=[(0,())]*(m+1)
    top=lambda a,b:(max(z[j][0] for j in o[a:b]),max(z[j][1] for j in o[a:b]))
    grid=sorted(set(range(0,N,6))|{N})
    for c in range(1,m+1):
        for b in grid[1:]:
            best[b][c]=min(((best[a][c-1][0]+(lambda x:x[0]*x[1]*(b-a))(top(a,b)),best[a][c-1][1]+(b,)) for a in grid if a<b and best[a][c-1] is not None),default=None)
    w=list(z); a=0
    for b in best[N][m][1]:
        x=top(a,b)
        for j in o[a:b]: w[j]=x
        a=b
    return w
need={id(q):(lambda z:max(b*d for b,d in [z[0]]+z[1]))(sizes([q])) for q in steps}; o=sorted(steps,key=lambda q:need[id(q)])      # the steps in the order of the size of their numbers
cut=[int(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 and sys.argv[3] else []; groups=[o[a:b] for a,b in zip([0]+cut,cut+[len(o)])]; assert all(groups)
for d,g in enumerate(groups):
    for e,q in enumerate(g): t=q[1]; assert rt[t].startswith('STEP%d;'%t); rt[t]='%d,%d,%d,%d'%(rows[t][0],rows[t][1],d,e)+rt[t][len('STEP%d'%t):]
assert not any(x.startswith('STEP') for x in rt)
ns='Set3Theta.%s'%A
with open(T+'%sSmat.lean'%A,'w') as f:
    f.write('import ThetaText\n\nnamespace %s\n\nopen QED.FourLoop.GroupV.Final QED.FourLoop.GroupV.Final.Theta\n\n'%ns)
    f.write('theta_mat l columns %d "%s"\n\nend %s\n'%(NF,'\n'.join(';'.join('%d/%d:%s'%(i,d,s(p)) for i,d,p in r) for r in Sd),ns))
with open(T+'%sData.lean'%A,'w') as f:
    f.write('import ThetaText\nset_option linter.dupNamespace false\n\nnamespace %s\n\nopen QED.FourLoop.GroupV.Final QED.FourLoop.GroupV.Final.Theta\n\n'%ns)
    f.write('theta_rows R columns %d use %d "%s"\n\n'%(N,D['use'],'\n'.join(rt)))
    for n,g in enumerate(groups):
        (B,D_),z=sizes(g); nc=sum(len(p) for q in g for p in q[5].values())
        if nc>5000: z=classes(z,3)
        print('cofactor coefficients',nc,'sizes',len(set(z)),sorted(set(z)) if len(set(z))<5 else '','group',n,'steps',len(g),'B',B,'D',D_,' columns: B max',max(b for b,_ in z),'D max',max(d for _,d in z),' size of a number in KB: max',max(b*d for b,d in z)*len(g)//8192,'mean',sum(b*d for b,d in z)*len(g)//8192//N)
        f.write('theta_steps g%d columns %d width %d degree %d "%s" "%s"\n\n'%(n,N,B,D_,'\n'.join('%d,%d'%x for x in z),'\n'.join(';'.join(['%d,%d'%(a,b),s(U),s(W),s(g_)]+['%d:%s'%(j,s(p)) for j,p in sorted(c.items())]) for a,b,U,W,g_,c in g)))
    f.write('noncomputable def A : ThetaAll := ⟨R.n, R.Xs.tree, R.tag.tree, [%s], %d, %d⟩\n\nend %s\n'%(', '.join('g%d'%n for n in range(len(groups))),Bb,Db,ns))
print('rows',len(rows),'base B',Bb,'D',Db)
