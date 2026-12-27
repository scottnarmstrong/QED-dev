exec(open('close2.py').read().split("if __name__")[0])
gens=[[VS[k][i] for k in range(K)] for i in range(len(lab))]
d1=[deriv(v) for v in gens]
allg=gens+d1; names=[(r,l,z,0) for r,l,z in lab]+[(r,l,z,1) for r,l,z in lab]
B=hermite([g[0] for g in allg if g[0]],N); print('index',sum(p[i].v for i,p in B))
cost=dict(a0=0,a1=0,c0=1,c1=2)
order=sorted(range(len(allg)),key=lambda k:(names[k][3],cost[names[k][0]]*(sum(x>0 for x in names[k][1])>=6),sum(x>0 for x in names[k][1]),names[k][2],sum(names[k][1]),names[k][1]))
rw=[];ch=[]
for k in order:
    if not allg[k][0]: continue
    v=[e.dig(0) for e in coords(allg[k][0],B)]
    for p,w in rw:
        f=v[p]
        if f: v=[(a-f*b)%q for a,b in zip(v,w)]
    if any(v):
        p=next(i for i,a in enumerate(v) if a); iv=pow(v[p],-1,q); rw.append((p,[a*iv%q for a in v])); ch.append(k)
print(len(ch)); 
for k in ch: print(names[k][0],''.join(map(str,names[k][1])),names[k][2:],end='; ')
pickle.dump([names[k] for k in ch],open('basis.pkl','wb'))
# matrix of D and target at eps=0 in this basis (at T0)
Bv=[allg[k] for k in ch]; 
def solve(vs,ks,lay=1):
    """coordinates of vectors in the chosen basis, as X"""
    n=len(ks); M=[[e for e in coords(b[0],B)] for b in ks]
    # Gauss over the local ring: rows M[i] = coords of basis i
    aug=[dict(enumerate(M[i])) for i in range(n)]
    return M
D1=[deriv(v) for v in Bv]
import numpy as np
M=[[e.dig(0) for e in coords(b[0],B)] for b in Bv]; W2=[[e.dig(0) for e in coords(b[0],B)] for b in D1]
def inv_mod(M):
    n=len(M);A=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(i for i in range(c,n) if A[i][c]);A[c],A[p]=A[p],A[c];iv=pow(A[c][c],-1,q);A[c]=[a*iv%q for a in A[c]]
        for i in range(n):
            if i!=c and A[i][c]: f=A[i][c];A[i]=[(a-f*b)%q for a,b in zip(A[i],A[c])]
    return [r[n:] for r in A]
Mi=np.array(inv_mod(M),dtype=object);At=np.array(W2,dtype=object).dot(Mi)%q
print('\nnonzero entries of the connection at d=4',int((At!=0).sum()))
nz=[set(np.nonzero(At[i])[0]) for i in range(N)]
def reach(s):
    s=set(s);st=list(s)
    while st:
        for y in nz[st.pop()]:
            if y not in s:s.add(y);st.append(y)
    return s
R=[reach([i]) for i in range(N)]; bl=sorted({frozenset(j for j in R[i] if i in R[j]) for i in range(N)},key=len,reverse=True); print('blocks by pattern',[len(b) for b in bl]); print('size of closure of each',sorted(len(r) for r in R))
def tosolve(v,Bv):
    """solve v = sum x_i b_i over the local ring by elimination with unit pivots; Bv lists of coordinates"""
    n=len(Bv);A=[list(r) for r in zip(*Bv)];b=list(v);piv=[]
    rowsleft=list(range(n))
    for c in range(n):
        p=next(i for i in rowsleft if A[i][c].u and A[i][c].v==0); rowsleft.remove(p); piv.append(p); iv=A[p][c].inv()
        A[p]=[a*iv for a in A[p]]; b[p]=b[p]*iv
        for i in range(n):
            if i!=p and A[i][c].u:
                f=-A[i][c]; A[i]=[x+f*y if y.u else x for x,y in zip(A[i],A[p])]; b[i]=b[i]+f*b[p]
    return [b[piv[c]] for c in range(n)]
C=[coords(b[0],B) for b in Bv]
ph={}
w=dict(zip('abcdghij',(1,2,1,2,1,1,1,1)))
def tot(w,fams=None):
    o={}
    for t in TAGS:
        if fams and t not in fams: continue
        for i,e in CS[0][t].items():
            e=e*(I(w[t[0]]) if isinstance(w[t[0]],int) else w[t[0]]); o[i]=o[i]+e if i in o else e
    return tosolve(coords(o,B),C)
f=lambda a,b:I(a)*I(b).inv()
Wt=dict(A=(1,2,1,2,1,1,1,1),B=(1,1,1,2,f(1,2),f(1,6),f(1,2),f(1,4)),C=(1,f(1,4),1,2,f(1,8),f(1,6),f(1,4),f(1,4)),R=(3,5,7,11,13,17,19,23))
nm=[names[k] for k in ch]
for k,ww in Wt.items():
    x=tot(dict(zip('abcdghij',ww)))
    print(k,sorted(collections.Counter(e.v for e in x if e.u).items()))
    for o in (-3,-2): print('  order',o,[nm[i][0]+''.join(map(str,nm[i][1])) for i,e in enumerate(x) if e.u and e.v==o])
x=tot(dict(zip('abcdghij',Wt['A'])))
full=[set() for _ in range(N)]
for i,b in enumerate(D1):
    y=tosolve(coords(b[0],B),C); full[i]={j for j,e in enumerate(y) if e.u}
print('entries of the full connection',sum(map(len,full)))
nz=full
for k in (0,1,2,3):
    S=reach([i for i,e in enumerate(x) if e.u and e.v<=-k]); print('order',k,'functions needed (pattern)',len(S))
pickle.dump((nm,),open('nm.pkl','wb'))
print('=== weights')
xs=[]
for fm in 'abcdghij':
    o={}
    for t in TAGS:
        if t[0]==fm:
            for i,e in CS[0][t].items(): o[i]=o[i]+e if i in o else e
    xs.append(tosolve(coords(o,B),C))
def dg(e,k): return e.dig(k) if e.u else 0
def null(M):
    M=[r[:] for r in M]; n=len(M[0]); piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]%q),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=pow(M[r][c],-1,q); M[r]=[a*iv%q for a in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: f=M[i][c];M[i]=[(a-f*b)%q for a,b in zip(M[i],M[r])]
        piv.append(c);r+=1
    out=[]
    for c in range(n):
        if c not in piv:
            v=[0]*n;v[c]=1
            for i,p in enumerate(piv): v[p]=-M[i][c]%q
            out.append(v)
    return out
def ratl(a):
    for d in range(1,130):
        n=a*d%q
        if n>q//2:n-=q
        if abs(n)<=120: return '%d/%d'%(n,d)
    return '?'
L=[sum(z>0 for z in nm[i][1]) for i in range(N)]
for lines in (8,7,6,5,4):
    I6=[i for i in range(N) if L[i]>=lines]
    M=[[dg(xx[i],-2) for xx in xs] for i in I6]
    ns=null(M) if M else []
    print('lines >=',lines,'equations',len(I6),'solutions',len(ns),[[ratl(a) for a in v] for v in ns][:8])
print('=== mirror')
co={t:tosolve(coords(CS[0][t],B),C) for t in TAGS}
for f0 in 'abcdghij':
    for a,b in ((0,1),(0,2),(1,2)):
        if all((not e.u and not g.u) or (e+(-g)).u==0 for e,g in zip(co[f0+str(a)],co[f0+str(b)])): print(f0,a,b,'equal')
pickle.dump(co,open('co.pkl','wb')) if False else None
ex=[(r,l) for r,l,z,dd in nm]; print('T-independent basis elements',sum(l[int(r[1])]<=0 for r,l in ex))
