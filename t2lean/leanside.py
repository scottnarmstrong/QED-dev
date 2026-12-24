"""transcription of the Lean densities (iTerm, aTerm, fgTerm, bTerm) mod p. Each term -> list of (value without U^(-(d-4)/2) e^{-key}, key exponent, U)."""
import sys,glob,re,subprocess,os; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H+'/..'); import lean
P=(1<<61)-1; inv=lambda a:pow(a%P,P-2,P); MUT=os.environ.get('MUT','')
def labels(x):
    D=lean.defs(glob.glob(H+f'/{x}.SetECertF3{x}Data*.lean'),r'f3'+x+r'Target_\d+'); T=[t for k in sorted(D,key=lambda s:int(s.split('_')[1])) for t in D[k]]
    C=lean.defs([f for f in glob.glob(H+f'/{x}.SetETraceCompletion*.lean')],r'f3'+x+'ScalelessCompletion'); assert len(C)==1; C=list(C.values())[0]; print('f3'+x,'target labels',len(T),'completion labels',len(C)); return T+(C if MUT!='nocompl' else [])
def dlab(x,pat): D=lean.defs([H+f'/{x}.Table.lean'],pat); return [t for k in sorted(D) for t in D[k]]
class Ring:
    def __init__(s,*n): s.n=tuple(n)+(1,)*(3-len(n)); s.N=s.n[0]*s.n[1]*s.n[2]
    def ix(s,a,b=0,c=0): return (a*s.n[1]+b)*s.n[2]+c
    def c(s,v): return [v%P]+[0]*(s.N-1)
    def t(s,*e): r=[0]*s.N; e=tuple(e)+(0,)*(3-len(e)); r[s.ix(*e)]=1; return r
    def add(s,*a): return [sum(z)%P for z in zip(*a)]
    def sc(s,a,k): return [z*k%P for z in a]
    def mul(s,a,b):
        r=[0]*s.N; n=s.n
        for i,x in enumerate(a):
            if x:
                A=(i//(n[1]*n[2]),i//n[2]%n[1],i%n[2])
                for j,y in enumerate(b):
                    if y:
                        B=(j//(n[1]*n[2]),j//n[2]%n[1],j%n[2]); C=[p+q for p,q in zip(A,B)]
                        if all(p<q for p,q in zip(C,n)): k=s.ix(*C); r[k]=(r[k]+x*y)%P
        return r
class G:
    def __init__(s,x,L,e,nu,d): s.x,s.L,s.e,s.nu,s.d=x,L,e,nu,d%P
    def mean(s,R,sv,cv,nu,lab):
        """aeval of (map C(sign)*gDim*gOpPow(gPow nu t)).sum at ring point sv (3), cv (6)"""
        q=f"{R.n[0]} {R.n[1]} {R.n[2]} {s.d}\n"+'\n'.join(' '.join(map(str,l))+' '+str(e) for l,e in zip(s.L,s.e))+'\n'+'\n'.join(' '.join(map(str,r)) for r in list(sv)+list(cv))+f'\n{len(lab)}\n'
        for l,c in lab:
            K=[max(nu[i]-l[i],0) for i in range(9)]; co=sum(z*pow(s.d,i,P) for i,z in enumerate(c))*(-1 if sum(l)%2 else 1)%P; q+=' '.join(map(str,K))+f' {co}\n'
        o=subprocess.run([H+'/wick'],input=q,capture_output=True,text=True); assert o.returncode==0,(o.stdout,o.stderr); return list(map(int,o.stdout.split()))[:-1]
def gmat(L,e,b):
    A=[[sum(b[i]*L[i][j]*L[i][k] for i in range(9))%P for k in range(3)] for j in range(3)]; v=[sum(b[i]*e[i]*L[i][j] for i in range(9))%P for j in range(3)]; return A,v
def pt(L,eM,b):
    A,v=gmat(L,eM,b); co=lambda r,c:(A[(r+1)%3][(c+1)%3]*A[(r+2)%3][(c+2)%3]-A[(r+1)%3][(c+2)%3]*A[(r+2)%3][(c+1)%3])
    U=sum(A[0][c]*co(0,c) for c in range(3))%P; adj=[[co(c,r)%P for c in range(3)] for r in range(3)]; iu=inv(U)
    S=[sum(adj[j][k]*v[k] for k in range(3))*iu%P for j in range(3)]; C=[adj[j][k]*iu%P*inv(2)%P for j in range(3) for k in range(j,3)]; F=sum(v[j]*S[j] for j in range(3))%P; return S,C,U,F   # F = gF/gU
Z=[0,0,0]; e1,e2,e3=[1,0,0],[0,1,0],[0,0,1]; s12,s13,s23,s123=[1,1,0],[1,0,1],[0,1,1],[1,1,1]
def pre(al,nu):
    r=1
    for i,n in enumerate(nu): r=r*pow(al[i],n-1,P)%P if n else r
    return r
def dens_i(d,al):
    al=al[:7]+[0,0]; nu=[1,1,1,3,2,2,2,0,0]; L=[e1,e2,e3,e1,s12,s123,s13,s12,s13]; e=[0,0,0,1,1,1,1,0,0]; g=G('i',L,e,nu,d); lab=labels('i'); pr=pre(al,nu); out={}
    tail=[s12,s13]; X={'1':L,'A':[e1,e2,e3,e1,s12,e3,e3]+tail,'B':[e1,e2,e3,e1,e2,e2,s13]+tail,'P':[e1,e2,e3,e1,e2,s23,e3]+tail,'PA':[e1,e2,e3,e1,e2,e3,e3]+tail,'PB':[e1,e2,e3,e1,e2,e2,e3]+tail}
    XC={'1':X['P'],'P':X['P'],'A':X['PA'],'PA':X['PA'],'B':X['PB'],'PB':X['PB']}
    eA=[0,0,0,1,1,0,0,0,0]; eB=[0,0,0,1,0,0,1,0,0]; eP=[0,0,0,1,0,0,0,0,0]; eM={'1':e,'P':e,'A':eA,'PA':eA,'B':eB,'PB':eB}; eE={'1':e,'A':eA,'B':eB,'P':eP,'PA':eP,'PB':eP}
    dm={'1':0,'A':al[2],'B':al[1]}; 
    for u in ('P','PA','PB'): dm[u]=al[1]+al[2]
    for u in X:
        for c in (0,1):
            LL=(XC if c else X)[u]; S,C,U,_=pt(LL,eM[u],al); _,_,U2,F=pt(LL,eE[u],al); assert U==U2
            nP=5 if 'P' in u else 1; nV=4 if len(u.replace('P','').replace('1','')) else 1; R=Ring(nP,nV,2 if c else 1)
            tP=R.t(1) if nP>1 else R.c(1); tV=R.t(0,1) if nV>1 else R.c(1)
            if c: Y2,Y3=S[1],S[2]; eps=R.t(0,0,1); sv=[eps,R.add(R.c(Y2),R.sc(eps,-Y2)),R.add(R.c(Y3),R.sc(eps,-Y3))]; cc=[0,0,0]+C[3:]
            elif 'P' in u: sv=[R.c(S[0]),R.c(S[1]*(1-S[0])),R.c(S[2]*(1-S[0]))]; cc=[C[0],-S[1]*C[0],-S[2]*C[0]]+C[3:]
            else: sv=[R.c(z) for z in S]; cc=C
            cv=[R.c(z) for z in cc]
            for q in (3,4,5): cv[q]=R.mul(cv[q],tP)
            if 'A' in u: cv[5]=R.mul(cv[5],tV)
            if 'B' in u: cv[3]=R.mul(cv[3],tV)
            r=g.mean(R,sv,cv,nu,lab)[R.ix(nP-1,nV-1,c)]
            if c: r=r*(2*S[0]-S[0]**2+d*C[0])%P*inv(2)%P
            out[u if not c else ('C' if u=='1' else u+'C')]=[(pr*inv(U*U)%P*r%P,(F+dm[u])%P,U)]
    return out,2
def dens_a(d,al):
    al=al[:8]+[0]; nu=[1,1,1,2,2,2,2,2,0]; L=[e1,e2,e3,e1,s12,e2,s23,e3,s13]; e=[0,0,0,1,1,1,1,1,0]; g=G('a',L,e,nu,d); lab=labels('a'); pr=pre(al,nu); out={}
    row=lambda l4,l6:[e1,e2,e3,e1,l4,e2,l6,e3,s13]
    X={'1':L,'A':row(s12,e3),'B':row(e1,s23),'P':row(e2,s23),'Q':row(s12,e2),'AB':row(e1,e3),'PA':row(e2,e3),'QB':row(e1,e2)}
    E={'1':e,'A':[0,0,0,1,1,1,0,0,0],'B':[0,0,0,0,0,1,1,1,0],'P':[0,0,0,1]+[0]*5,'Q':[0]*7+[1,0],'AB':[0]*5+[1,0,0,0]}; E['PA']=E['P']; E['QB']=E['Q']
    dm={'1':0,'A':al[2],'B':al[0],'P':al[1]+al[2],'Q':al[0]+al[1],'AB':al[0]+al[2]}; dm['PA']=dm['P']; dm['QB']=dm['Q']
    wA=[0,0,0,0,0,1]; wB=[1,0,0,0,0,0]; wP=[0,0,0,1,1,1]; wQ=[1,1,0,1,0,0]; top={'1':[],'A':[(wA,3)],'B':[(wB,3)],'P':[(wP,6)],'Q':[(wQ,6)],'AB':[(wB,3),(wA,3)],'PA':[(wP,6),(wA,3)],'QB':[(wQ,6),(wB,3)]}
    for u in X:
        S,C,U,F=pt(X[u],E[u],al); w=top[u]; R=Ring(*[k+1 for _,k in w]); cv=[R.c(z) for z in C]
        for n,(ww,k) in enumerate(w):
            for q in range(6):
                if ww[q]: cv[q]=R.mul(cv[q],R.t(*[int(m==n) for m in range(len(w))]))
        r=g.mean(R,[R.c(z) for z in S],cv,nu,lab)[R.ix(*[k for _,k in w])if w else 0]; out[u]=[(pr*inv(U*U)%P*r%P,(F+dm[u])%P,U)]
    return out,1
def dens_g(d,al):
    al=al[:7]+[0,0]; nu=[1,1,1,2,3,2,2,0,0]; L=[e1,e2,e3,e1,s12,s123,e2,s13,s23]; e=[0,0,0,1,1,1,1,0,0]; g=G('g',L,e,nu,d); lab=labels('g'); D_=dlab('g',r'fgDelLabels\d+'); print(' fgDel labels',len(D_)); pr=pre(al,nu); out={}
    row=lambda a,b:[e1,e2,e3,e1,a,b,e2,s13,s23]; X={'1':L,'A':row(s12,e3),'P':row(e2,s23),'Q':row(e1,s13),'PA':row(e2,e3),'QA':row(e1,e3)}; X['D']=X['AD']=X['A']
    E={'1':e,'D':e,'A':[0,0,0,1,1,0,1,0,0],'P':[0,0,0,1]+[0]*5,'Q':[0]*6+[1,0,0]}; E['AD']=E['A']; E['PA']=E['P']; E['QA']=E['Q']
    dm={'1':0,'D':0,'A':al[2],'AD':al[2],'P':al[1]+al[2],'Q':al[0]+al[2]}; dm['PA']=dm['P']; dm['QA']=dm['Q']
    wP=[0,0,0,1,1,1]; wQ=[1,0,1,0,0,1]; mom={'A':((1,1),1),'PA':((0,1),0),'QA':((1,0),0),'AD':((0,0),1)}; u_=inv(al[2]+al[5]); x=al[5]*u_%P
    f=(2+(d*d-4)*x*inv(2))%P; rho=x*(2-x)*(2+(d-2)*x)%P; info={}
    for n in X:
        S,C,U,F=pt(X[n],E[n],al); iu=pr*inv(U*U)%P; ex=(F+dm[n])%P; w=wP if 'P' in n else wQ if 'Q' in n else None; k=5 if w else 0
        R=Ring(k+1,2 if 'A' in n else 1)
        if 'A' in n:
            v,e0=mom[n]; sv=[S[0],S[1],x*(e0-v[0]*S[0]-v[1]*S[1])]; cc=[C[0],C[1],-x*(v[0]*C[0]+v[1]*C[1]),C[3],-x*(v[0]*C[1]+v[1]*C[3]),x*x*(v[0]*C[0]+2*v[0]*v[1]*C[1]+v[1]*C[3])]
        else: sv,cc=S,C
        sv=[R.c(z) for z in sv]; cv=[R.c(z) for z in cc]
        if 'A' in n: cv[5]=R.add(cv[5],R.t(0,1))
        if w:
            for q in range(6):
                if w[q]: cv[q]=R.mul(cv[q],R.t(1))
        if 'D' in n:
            r=g.mean(R,sv,cv,[0]*9,[([0,0,0,-1,-1,0,-1,0,0],[-1])]); s3=sv[2]; c3=cv[5]   # coefficient -1 cancels the lift sign: plain gOpPow
            h=R.add(R.sc(s3,8),R.sc(R.mul(s3,R.mul(s3,s3)),-2*(d-2)),R.sc(R.mul(R.add(R.sc(s3,d+2),R.c(-4)),c3),2*(d-2))); r=R.sc(R.mul(h,r),64*(d-1)*(d-2))
        else: r=g.mean(R,sv,cv,nu,lab)
        r=r[R.ix(k,1 if 'A' in n else 0)]
        if 'A' in n: r=r*inv(2)%P*u_%P
        if n=='A':
            Ro=Ring(1); D=g.mean(Ro,[Ro.c(z) for z in S],[Ro.c(z) for z in C],[1,1,0,2,3,0,2,0,0],D_)[0]; _,_,_,FD=pt(X['D'],E['D'],al)
            out[n]=[(iu*D%P*(u_*f+rho)%P,FD,U),(iu*(r-u_*f*D)%P,ex,U)]; info['Delta']=D
        else: out[n]=[(iu*r%P,ex,U)]
    return out,2
def dens_b(d,al):
    al=al[:7]+[0,0]; nu=[1,1,1,2,2,3,2,0,0]; L=[e1,e2,e3,e1,s12,e2,s23,s13,s23]; e=[0,0,0,1,1,1,1,0,0]; g=G('b',L,e,nu,d); lab=labels('b'); D_=dlab('b',r'bDel\d+'); print(' bDel labels',len(D_)); pr=pre(al,nu); out={}; h=inv(2)
    V=(al[2]+al[6])%P; x=al[6]*inv(V)%P; a0,a1,a2,a3,a4,a5,a6=al[:7]; EA=V*x*x%P
    f=(2+(d*d-4)*x*h)*inv(V)%P; rho=x*(2-x)*(2+(d-2)*x)%P
    for S in ('1','P','B','D','E','BE','DE'):
        W=(a0+a3+(0 if S=='P' else a4))%P; Q=(a3 if S=='P' else a3+a4)*inv(W)%P; Y=0 if S=='P' else a4*inv(W)%P; tau=S in ('1','P','D')
        for A in (0,1):
            rh=(not A) and S in ('1','P','B'); T=(a1+a4+a5 if S=='P' else a1+a5+tau*a4*(a0+a3)*inv(W))+rh*a2*a6*inv(V); T%=P
            z=0 if S=='P' else (a5+tau*a4*a0*inv(W)+rh*a2*a6*inv(V))*inv(T)%P; vals=dict(z=z,w=inv(2*T),p=inv(2*W),q=Q,y=Y,u=inv(2*V),x=x)
            def core(lb,n0,A):
                """bCoreNum S (then bOpA if A) of the numerator lb, evaluated at bPt; ring axes: (P or B degree or q), z, u"""
                k0=5 if S=='P' else 3 if 'B' in S else 2 if 'D' in S else 0; soft='E' in S or 'D' in S; R=Ring(k0+1,2 if soft else 1,2 if A else 1); v={k:R.c(t) for k,t in vals.items()}
                if A: v['u']=R.sc(R.t(0,0,1),vals['u'])
                if 'B' in S: v['p']=R.sc(R.t(1),vals['p'])
                if soft: v['z']=R.t(0,1); v['w']=R.c(0)
                if 'D' in S: v['p']=v['y']=R.c(0); v['q']=R.t(1)
                M=R.mul; one=R.c(1); omz=R.add(one,R.sc(v['z'],-1)); yw=M(v['y'],v['w']); xw=M(v['x'],v['w'])
                sv=[R.add(v['q'],R.sc(M(v['y'],v['z']),-1)),v['z'],M(v['x'],omz)]
                cv=[R.add(v['p'],M(v['y'],yw)),R.sc(yw,-1),M(v['x'],yw),v['w'],R.sc(xw,-1),R.add(v['u'],M(v['x'],xw))]
                if S=='P': cv[3:]=[M(q,R.t(1)) for q in cv[3:]]
                r=g.mean(R,sv,cv,n0,lb)[R.ix(k0,1 if soft else 0,1 if A else 0)]
                if 'D' in S:
                    # pderiv q q z at 0 = 2 * coefficient ; times E[D3 D4 D5] (then bOpE of it for DE)
                    R1=Ring(1,2) if S=='DE' else Ring(1); v={k:R1.c(t) for k,t in vals.items()}
                    if S=='DE': v['z']=R1.t(0,1); v['w']=R1.c(0)
                    M=R1.mul; yw=M(v['y'],v['w']); xw=M(v['x'],v['w'])
                    sv=[R1.add(v['q'],R1.sc(M(v['y'],v['z']),-1)),v['z'],M(v['x'],R1.add(R1.c(1),R1.sc(v['z'],-1)))]
                    cv=[R1.add(v['p'],M(v['y'],yw)),R1.sc(yw,-1),M(v['x'],yw),v['w'],R1.sc(xw,-1),R1.add(v['u'],M(v['x'],xw))]
                    r=2*r*g.mean(R1,sv,cv,[0]*9,[([0,0,0,-1,-1,-1,0,0,0],[-1])])[R1.ix(0,1) if S=='DE' else 0]%P
                if 'E' in S: r=r*(2*z-z*z+d*vals['w'])%P
                return r
            sc={'1':1,'P':1,'B':1,'D':inv(16),'E':h,'BE':h,'DE':inv(32)}[S]; U=V*W*T%P; fac=pr*inv(U*U)%P*sc%P
            EO=(a1+W*Q*Q if S=='P' else a0+T*z*z if 'B' in S else W*Q*Q+T*z*z)%P; r=core(lab,nu,A); nm=(S if S!='1' or not A else '')+('A' if A else '')
            if not A: out[nm]=[(fac*r%P,(EO+(a2 if S=='P' else EA))%P,U)]
            else:
                I=0 if S in ('P','D','DE') else core(D_,[1,1,0,2,2,3,0,0,0],0); print('  bIns',S,'zero' if I==0 else 'nonzero')
                out[nm]=[(fac*I%P*(f+rho)%P,(EO+EA)%P,U),(fac*(r-I*f)%P,(EO+a2)%P,U)]
    return out,2
