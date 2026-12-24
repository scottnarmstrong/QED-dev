"""exact identity of a2.json, a2a.json, a2b.json with the density A_d of SETE-A2-GLUING, section 2; d a variable.
(1) term by term with the formulas of the text and a2_tables.txt (own reading);  (2) the bare terms Xa, Xb with the Lean targets f2aV0pTarget, f2bV0pTarget completed by the scaleless labels.
usage: ident_a2.py a2 [ctrl]  (QED_ROOT for part 2)"""
import sys
fam=sys.argv[1]; sys.argv=['ident.py','j2',__file__.rsplit('/src',1)[0]+'/'+fam+'.json']+sys.argv[2:]
from ident import *
d=X['d']; a=[X[l] for l in LN]; b5=n==5; Ndet=8*(d-1)*(d-2)
rd=lambda s:zero+eval(s,{'__builtins__':{}},{'d':d}); P={};c={};I={};G={}; cur=None
for l in open(H+'/inp/a2_tables.txt'):
    if m:=re.match(r'P_(\d)(\d):  c = (.*)',l): cur=(int(m[1]),int(m[2])); c[cur]=rd(m[3])
    elif l[:4]=='Ins(': cur='I'
    elif m:=re.match(r'  r\^(\d) y\^(\d): (.*)',l): (I if cur=='I' else P.setdefault(cur,{}))[int(m[1]),int(m[2])]=rd(m[3])
    elif m:=re.match(r'  (\(.*?\)): (.*)',l): G[eval(m[1])]=rd(m[2])
half=fmpq(1,2); A0,A1,A3,A4=a[:4]; A5=a[4] if b5 else None; q=lambda p:Q(zero+p)
def ref():
    """{term: (U, exponent, N(d)*density/(U^(-d/2) e^-E))}, prefactors included"""
    R={}
    if fam!='a2b':
        S=A0+A3; Sp=A1+A5; t=A1+A4+A5; tp=A0+A3+A4; U=t*S+A4*Sp; iU=inv(U); v=[q(t)*iU,q(-A4)*iU,q(tp)*iU,q(A3*t+A4*A1)*iU,q(A5*tp+A4*A0)*iU]; E0=q(A3+A4)*v[3]+q(A4+A5)*v[4]; pf=q(A3*A4*A5); r=Q(zero)
        for k,z in G.items():
            m=q(z)
            for x,e in zip(v,k):
                if e: m=m*x**e
            r=r+m
        R['Xa']=(U,E0,pf*r); CA=4*(d-2)**3*(d-1)*(d+2)*(d+4); h=lambda y:y+q((d-2)*-half)*y*y
        R['Aa']=(S*t,q(A3**2)*inv(S)+q(A1),pf*q(-CA)*inv(t)**3*h(q(A3)*inv(S))); R['Ba']=(Sp*tp,q(A5**2)*inv(Sp)+q(A0),pf*q(-CA)*inv(tp)**3*h(q(A5)*inv(Sp)))
    if fam!='a2a':
        aa,b,e,f=A1,A0,A4,A3; T=aa+e; w=inv(T); x=q(e)*w; dl=q(aa*e)*w; phi=inv(1+A5)**2 if b5 else q(one); pf=q(e*f*f*half)*phi
        D3=lambda r,y:q(d*half)*r+q(2*one)*y+q(-one)*y*y; ev2=lambda t,r,y:sum((q(z)*(r**i if i else q(one))*(y**j if j else q(one)) for (i,j),z in t.items()),Q(zero)); pw=lambda k:(w if k[0] else q(one))*(x**k[1] if k[1] else q(one))
        UK=T*(b+f)+aa*e; rK=q(T)*inv(UK); yK=(q(f)+dl)*rK; EK=(q(f)+dl)*yK+q(e)*x; r=inv(b+f); y=q(f)*r; EF=q(f)*y+q(e)*x; ES=q(f)*y+q(aa); UF=T*(b+f)
        fdw=q(2*one)*w+q((d**2-4)*half)*w*x; rho=x*(q(2*one)+q(-one)*x)*(q(2*one)+q(d-2)*x); s=lambda f_,ks:sum((f_(k)*pw(k) for k in ks),Q(zero)); K1=[k for k in P if k[0]==1]; mi=q(-one); Iy=ev2(I,r,y)
        R['Xb']=(UK,EK,pf*s(lambda k:ev2(P[k],rK,yK),P)); R['AFb']=(UF,EF,mi*pf*Iy*(rho+fdw)); R['ASb']=(UF,ES,mi*pf*(s(lambda k:ev2(P[k],r,y),K1)+mi*Iy*fdw))
        R['Db']=(UF,EF,mi*pf*D3(r,y)*s(lambda k:q(c[k]),P)); R['DAb']=(UF,ES,pf*D3(r,y)*s(lambda k:q(c[k]),K1))
        sF=q(f*Ndet)*(q(4*one)*y+q(-2*(d-2))*y*y)*phi*q(e); R['JF']=(UF,EF,mi*sF*(q(4*one)*x+q(d-2)*x*x+q((d-2)**2*half)*w)); R['JS']=(UF,ES,sF*q((d-2)**2*half)*w)
    return R
def cmpA(J,R,names=None):
    bad=[]
    for x in J['terms']:
        if names and x['name'] not in names: continue
        u,e,r=jterm(J,x); U,E,V=R[x['name']]; pre=one
        for z,k in zip(a,J['nu']): pre*=z**(k-1)
        if u!=U: bad.append((x['name'],'U'))
        if (e-E).p!=0: bad.append((x['name'],'E'))
        if (q(pre*Ndet)*r-q(J['scale']*one)*V).p!=0: bad.append((x['name'],'num'))
    if not names and sorted(x['name'] for x in J['terms'])!=sorted(R): bad.append('names')
    return bad
R_ctx=R; R=ref(); bad=cmpA(J,R); print(fam,': JSON =',J['scale'],'* density, d a variable, all',len(R),'terms:','EQUAL' if not bad else bad)
if 'ctrl' in sys.argv:
    rnd=random.Random(4); hit={}
    for k in range(100):
        K=json.loads(json.dumps(J)); x=rnd.choice(K['terms']); m=rnd.choice(x['num']); kind=('coefficient +1','sign','left out','atom power +1','times (d-3)')[k%5]
        if kind[0]=='c': m[0][0]+=1
        elif kind=='sign': m[0]=[-z for z in m[0]]
        elif kind=='left out': x['num'].remove(m)
        elif kind[0]=='a':
            if not m[1]: continue
            rnd.choice(m[1])[1]+=1
        else: m[0]=[(m[0][i-1] if i else 0)-3*(m[0][i] if i<len(m[0]) else 0) for i in range(len(m[0])+1)]
        z=hit.setdefault(kind,[0,0]); z[1]+=1; z[0]+=bool(cmpA(K,R,[x['name']]))
    print('  controls found:',{k:'%d/%d'%tuple(v) for k,v in hit.items()})
# (2)
if fam!='a2' and 'QED_ROOT' in os.environ:
    import subprocess; sys.path.insert(0,H+'/trace'); from objs import geo,tokens,numer
    g=fam[2]; s=subprocess.run(['git','-C',os.environ['QED_ROOT'],'show','origin/he6:QED/ThreeLoopE/SetECertF2%sV0p.lean'%g],capture_output=True,text=True).stdout; L={}
    for q_ in re.findall(r'def f2%sV0pTarget_\d+ .*?:=(.*?)/--'%g,s,re.S):
        q_=re.sub(r'\.ofNat\s+(\d+)',r'\1',q_); q_=re.sub(r'\.negSucc\s+(\d+)',lambda m:str(-int(m[1])-1),q_); L.update({tuple(z):w for z,w in eval(q_.strip())})
    s=subprocess.run(['git','-C',os.environ['QED_ROOT'],'show','origin/he6:QED/ThreeLoopE/SetECtNumF2%sV0.lean'%g],capture_output=True,text=True).stdout; Rem={tuple(z):w[0] for z,w in eval(re.search(r'def ctF2%sV0Rem : LinComb :=(.*?)\n\n'%g,s,re.S)[1].strip())}
    V,m2=geo('2'+g); O={(l[0],l[1],l[3],l[4],l[5]):list(z) for l,z in numer('p',tokens('2'+g),V,m2)}; tr=lambda z:tuple(z[:max([i+1 for i,w in enumerate(z) if w],default=0)])
    Of=O
    if g=='b':      # own fifth line (k1+p)^2, Lean (k0+k1)^2: D5 = D4-D3+D0+D1-1-D5' (Euclidean denominators, p^2=-1); D = -(Lean denominator)
        T_={}
        def put(l,w,k):
            if k==0: z=T_.setdefault(l,[0]*12); [z.__setitem__(i,z[i]+w_) for i,w_ in enumerate(w)]; return
            for j,sg in ((3,1),(2,-1),(0,1),(1,1),(None,-1),(4,-1)): m=list(l); (m.__setitem__(j,m[j]-1) if j is not None else None); put(tuple(m),[sg*w_ for w_ in w],k-1)
        for l,w in O.items(): put(l[:4]+(0,),[(-1)**(sum(l)%2)*w_ for w_ in w],-l[4])
        O={l:[(-1)**(sum(l)%2)*w_ for w_ in w] for l,w in T_.items() if any(w)}
    print('  labels: own',len(O),'Lean',len(L),'Lean labels with another coefficient:',sum(tr(O.get(l,[]))!=tr(z) for l,z in L.items()),'| the other own labels at d=4 = ct Rem list:',{l:sum(z*4**i for i,z in enumerate(w)) for l,w in O.items() if l not in L and sum(z*4**i for i,z in enumerate(w))}==Rem,len(Rem), '| own labels not in Lean that vanish at d=4:',[l for l,w in O.items() if l not in L and not sum(z*4**i for i,z in enumerate(w))])
    # Gaussian mean by derivatives in all 5 parameters, the numerator-only line 5 of f2b then put to 0
    B=fmpq_mpoly_ctx.get(['a0','a1','a3','a4','a5','d'],Ordering.degrevlex); y0,y1,y3,y4,y5,dd=B.gens(); ys=[y0,y1,y3,y4,y5]; vec=[(1,0,0,0),(0,1,0,0),(1,0,1,1),(1,1,1,1),((0,1,1,1) if g=='a' else tuple(V[5][:2])+(V[5][3],m2[5]))]
    print('  lines (k0,k1,p,m^2):',vec)
    M=[[sum((y*v[i]*v[j] for y,v in zip(ys,vec)),B.constant(0)) for j in (0,1)] for i in (0,1)]; bb=[sum((y*v[i]*v[2] for y,v in zip(ys,vec)),B.constant(0)) for i in (0,1)]
    U=M[0][0]*M[1][1]-M[0][1]**2; F=sum((y*(v[3]-v[2]**2) for y,v in zip(ys,vec)),B.constant(0))*U+bb[0]**2*M[1][1]-2*bb[0]*bb[1]*M[0][1]+bb[1]**2*M[0][0]
    dU=[U.derivative(i) for i in range(5)]; dF=[F.derivative(i) for i in range(5)]; memo={(0,)*5:(B.constant(1),0)}
    def gg(k):
        if k in memo: return memo[k]
        i=next(i for i in range(5) if k[i]); p,m=gg(k[:i]+(k[i]-1,)+k[i+1:]); r=-U*U*p.derivative(i)+U*(m+dd*fmpq(1,2))*dU[i]*p+p*(dF[i]*U-F*dU[i]); m+=2
        while m and r!=0:
            z,s_=divmod(r,U)
            if s_!=0: break
            r=z; m-=1
        memo[k]=(r,m); return memo[k]
    O=Of; par=(1,1,2,2,2) if g=='a' else (1,1,3,2,0); xt=next(x for x in J['terms'] if x['name']=='X'+g); u,e,r=jterm(J,xt); by={}
    for l,z in O.items():
        k=tuple(p-w for p,w in zip(par,l)); p,m=gg(k); by[m]=by.get(m,B.constant(0))+p*sum((dd**i*w for i,w in enumerate(z)),B.constant(0))*(-1)**(sum(l)%2)
    im=[X[v] if v in X else zero for v in ['a0','a1','a3','a4','a5','d']]
    conv=lambda p:p.compose(*im,ctx=globals()['R_ctx']) if p!=0 else zero
    W=Q(zero); Q.T[str(u)]=u
    for m,p in by.items(): W=W+Q(conv(p),{str(u):m})
    print('  U and F of the lines:',conv(U)==u,(e-Q(conv(F),{str(u):1})).p==0)
    for k in [s_*t for s_ in (1,-1) for t in (fmpq(1,2),1,2,4)]:
        if (q(Ndet)*r-q(k*J['scale']*one)*W).p==0: print('  N(d) * term X%s = %s * scale * Gaussian mean of (Lean target + scaleless labels), parent'%(g,k),par); break
    else: print('  term X%s: no such multiple'%g)
