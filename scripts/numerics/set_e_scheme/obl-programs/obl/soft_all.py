"""O3: exact lower bound for the order of the bare F2 density of every family on every soft face X (photons of X: -2; the electron lines whose open photons all lie in X: -1).
order >= 2|X| - sum nu_e + lowest weight of N (the leading part could vanish as a function of the parameters);  N polynomial in the soft means (weight 1), soft covariances (2) and hard variables (free), d symbolic.  No letter is needed where the bound is >= 1."""
from exact import *
NU=dict(a=(1,1,1,2,2,2,2,2,0),b=(1,1,1,2,2,3,2,0,0),c=(1,1,1,2,2,2,2,2,0),d=(1,1,1,2,2,2,2,2,0),g=(1,1,1,2,3,2,2,0,0),h=(1,1,1,4,2,2,0,0,0),i=(1,1,1,3,2,2,2,0,0),j=(1,1,1,3,3,2,0,0,0))
g_=B.gens()
for f in sys.argv[1]:
    nu=NU[f]; L,e,N=fam(f,nu); cov={i:frozenset(k for k in range(3) if L[i][k]) for i in range(9) if e[i] and nu[i]}
    out=[]
    for n in (1,2,3):
        for XX in itertools.combinations(range(3),n):
            H=[k for k in range(3) if k not in XX]; lines=[i for i in cov if cov[i]<=set(XX)]; s={};c={}
            if n==3: P=N; W_=(1,1,1,2,2,2,2,2,2,0); ws=sorted({sum(int(p_)*q_ for p_,q_ in zip(ee,W_)) for ee in P.to_dict()})
            else:
                if n==2:
                    i,j=XX; h_=H[0]; s={i:a,j:b}; c={(i,i):AA,(i,j):MM,(j,j):BB}
                    cl=sorted({tuple(sorted(cov[l]&set(XX))) for l in cov if h_ in cov[l]}); vs=dict(zip(cl,(q,y,x,r))); kap=sm(vs.values(),O); R1={k:-sm((v for z,v in vs.items() if k in z),O) for k in XX}
                    cc=lambda k,l:c[min(k,l),max(k,l)]; s[h_]=kap+R1[i]*a+R1[j]*b; new={k:R1[i]*cc(i,k)+R1[j]*cc(j,k) for k in XX}; hh=u+R1[i]*new[i]+R1[j]*new[j]
                    for k in XX: c[min(k,h_),max(k,h_)]=new[k]
                    c[h_,h_]=hh; W_=(1,1,2,2,2)+(0,)*7
                else:
                    i=XX[0]; h1,h2=H; k1,k2,R1,R2,C1,C12,C2=b,MM,BB,q,y,x,r; s={i:a,h1:k1+R1*a,h2:k2+R2*a}; c={(i,i):AA}
                    if all(i in cov[l] for l in cov if h1 in cov[l] or h2 in cov[l]): R1,R2=-k1,-k2; s={i:a,h1:k1+R1*a,h2:k2+R2*a}
                    st=lambda k,l,v:c.__setitem__((min(k,l),max(k,l)),v); st(i,h1,R1*AA); st(i,h2,R2*AA); st(h1,h1,C1+R1*R1*AA); st(h2,h2,C2+R2*R2*AA); st(h1,h2,C12+R1*R2*AA); W_=(1,0,2)+(0,)*9
                im=[s[k] for k in range(3)]+[c[k] for k in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))]+[d]; P=N.compose(*im,ctx=B); ws=wt(P,W_)
            o=2*n-sum(nu[l] for l in lines)+ws[0]; out.append((''.join(map(str,XX)),lines,o)); print(f'f3{f} soft photons',''.join(map(str,XX)),'electrons',lines,'order >=',o,'<-- letter' if o<=0 else '',flush=True)
