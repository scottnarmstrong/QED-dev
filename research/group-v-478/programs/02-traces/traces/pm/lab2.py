"""lab2.py REP=WORD:g:start:rv ... [evals]: the change to labels without weights.  The variables are the halves of the labels,
z' = z/2: a scalar product c0 + sum c_z z/2 is c0 + sum c_z z' with integers; all digits 2^w-1, ..., 1 have a step."""
import sys,time
sys.dont_write_bytecode=True; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm'))
import labgen; from labgen import *
def form(J):
    VS=sorted((v,ij) for ij,v in VAR.items() if ij[0]<=ij[1])
    return [{(1<<(4*z) if z>=0 else 0):c for z,c in J.G[i][j].items() if c} for v,(i,j) in VS]
# ---- notes for link/p2/pm/PMLabel.lean (md5 28513311): claims, uses, tags
# claims: ('dead',) ('waste',) ('start',F,t) ('fld',p,F,J,t) ('cnt',t) ('lab',t) ('five',t) ('fin',); tails: ('one',) ('vec',q) ('opn',Q)
def newF(p,v,w,F,t,d): return ('fld',p+w,F,None,t) if d==0 else ('fld',p,((v,w),)+F,(d,),t)
def take(c,u):
    """what is left of the claim c after the use u"""
    k=u[0]
    if k in ('all','wei','fin','layC','lay5'): return ('dead',)
    if k=='lay':
        F,t=c[1],c[2]; return ('start',F,('opn',tuple(q for q in t[1] if q==0) if t[0]=='opn' else ()))
    if k=='zer': return ('start',c[1],('opn',tuple(q for q in c[2][1] if q)))
    if k=='con': return ('fld',c[1],c[2],c[3],('opn',tuple(q for q in c[4][1] if q!=u[1])))
    J=c[3] if c[3] is not None else tuple(range(1<<c[2][0][1])); assert u[1] in J,(c,u); return c[:3]+(tuple(x for x in J if x!=u[1]),)+c[4:]
def need(c,us):
    """the part of the claim c of a stored register that the uses us take (for `all` the claim of the copy stands in us)"""
    if c[0]=='start' and c[2][0]=='opn':
        Q=set()
        for u in us: Q|=set(c[2][1])-{0} if u[0]=='lay' else {0} if u[0]=='zer' else set(u[1][2][1])
        return c[:2]+(('opn',tuple(q for q in c[2][1] if q in Q)),)
    if c[0]=='fld' and c[2] and us[0][0]!='all':
        J=c[3] if c[3] is not None else tuple(range(1<<c[2][0][1])); d={u[1] for u in us}; return c if d==set(J) else c[:3]+(tuple(x for x in J if x in d),)+c[4:]
    if c[0]=='fld' and c[4][0]=='opn' and us[0][0]!='all': return c[:4]+(('opn',tuple(q for q in c[4][1] if q in {u[1] for u in us})),)
    return c
def labels2(J,g,Yb,Xb,bdY,bdX,N,ex):
    A=LG(); F=form(J)
    unit=lambda m:sum((m>>(4*z)&15)<<(3*z) for z in range(14))
    full=lambda bl:[((c<<EX)+k,x) for c,l in bl for k,x in l]
    ex4=lambda k:sum((k>>(3*v)&7)<<(4*v) for v in range(14))
    KD=11+4*AA; Y=A.give(Yb,*bdY); X=X0=A.give(Xb,*bdX); rnd=random.Random(1); info={}
    N_=A.note={}
    def go(reg,tag):
        fk=full(A.regs[reg]); mx=[max((k>>(3*v)&7 for k,_ in fk),default=0) for v in range(14)]
        c0,order=search([ex4(k)|((k>>(EX+KD)&15)<<56) for k,_ in fk],F,N,ex,rnd) if fk else (0,[]); order=[v for v in order if mx[v]]
        pos={}; p=0; mv=[]
        for v in order: pos[v]=p; mv.append(((1<<mx[v].bit_length())-1<<(3*v),EX+p-3*v)); p+=mx[v].bit_length()
        kp=p
        if tag: mv.append((7<<(EX+KD),p-KD)); p+=3
        assert p<=35; info[reg]=(len(fk),'order search',c0,'bits',p,'order',[(v,mx[v]) for v in order])
        r=A.relay(reg,mv); fm={v:((1<<mx[v].bit_length())-1)<<pos[v] for v in order}; km=7<<kp if tag else 0
        S=A.mstep([(1,0,0,0,0,r)],fm[order[0]] if order else km)
        FF=tuple((v,mx[v].bit_length()) for v in order); tl=('opn',(1,2,3,4)) if tag else ('one',); N_[reg]=(('start',FF,('opn',(0,1,2,3,4)) if tag else tl),None)
        N_[r]=(('fld',0,FF,None,tl),[('lay',reg)]); N_[S]=(N_[r][0],[('all',r)])
        for i,v in enumerate(order):
            m=fm[v]; u=1<<pos[v]; nx=fm[order[i+1]] if i+1<len(order) else km; R=None; top=(1<<mx[v].bit_length())-1
            for e in range(top,0,-1):
                T=[]; first=e>=mx[v]           # the largest digit is multiplied straight from S
                if R is not None: T+=[(c,m,e*u,u,unit(lm),R) for lm,c in F[v].items()]
                if first: T+=[(c,m,e*u,u,unit(lm),S) for lm,c in F[v].items()]
                if e<=mx[v]: T.append((1,m,(e-1)*u,0,0,S))
                if e>mx[v]: assert not any(c&m==e*u for c,_ in A.regs[S])      # an empty step, with Hint.nil
                us=([('mul',e,R)] if R is not None else [])+([('mul',e,S)] if first else [])+([('cop',e-1,S)] if e<=mx[v] else [])
                R=A.mstep(T,(m if e>1 else 0)|(nx if e==1 else 0)); N_[R]=(newF(pos[v],v,mx[v].bit_length(),FF[i+1:],tl,e-1),us)
            S=R
        return S,(km,kp)
    nm=A.st['m']; S0,_=go(Y,False); a=A.st['m']; SX,(km,kp)=go(X,True); b=A.st['m']
    if len(Xb)<2: X=A.mstep([(1,0,0,0,0,X)],15<<KD); Xb=A.regs[X]; N_[X]=(take(N_[X0][0],('lay',)),[('all',X0)])
    ks=range(1,6); g3=lambda i,j:1<<(3*VAR[i,j])
    n=len(J.seq); w=[dict() for _ in range(5)]
    for j,z in enumerate(J.seq):
        if z[0]=='p':
            for q,e in J.lv(z[1]): l=J.li[z[1]]; w[q][l]=w[q].get(l,0)+e*J.sgn((j+J.start)%n)
    w=[{l:c for l,c in q.items() if c} for q in w]
    A.zero=A.mstep([(1,15<<KD,k<<KD,k<<KD,g3(0,k-1) if k>1 else 0,X) for k in ks],0,zero=True)
    N_[A.zero]=(('waste',),[('zer',X)]); c0=A.st['m']; W={}
    for q in range(1,5): W[q]=A.mstep([(c,km,k<<kp,k<<kp,unit(lm),SX) for k in ks for lm,c in F[VAR[min(q,k-1),max(q,k-1)]].items()],0)
    for q in W: N_[W[q]]=(('fld',0,(),None,('vec',q)),[('con',q,SX)])
    d0=A.st['m']
    # the weights 2^(T-d): the 14 digits stay, their sum stands at the bits 0-6 of the code
    keep=[(7<<(3*i),0) for i in range(14)]+[(7<<(3*i),EX-3*i) for i in range(14)]; U={}
    RD={q:A.relay(r,keep) for q,r in [(0,S0),*W.items()]}
    T=6; A.T=T; assert all(sum(k>>(3*i)&7 for i in range(14))<=T for r in RD.values() for k,_ in full(A.regs[r]))
    for q,r in RD.items():
        # first a copy with factor 1, which sorts the records by the degree
        r1=A.mstep([(1,0,0,0,0,r)],127); U[q]=A.mstep([(1<<(T-d),127,d,d,0,r1) for d in range(T+1)],0)
        tl=('vec',q) if q else ('one',); N_[r]=(('cnt',tl),[('layC',W[q] if q else S0)]); N_[r1]=(('cnt',tl),[('all',r)]); N_[U[q]]=(('lab',tl),[('wei',r1)])
    d1=A.st['m']
    pos5=[5*i for i in range(8)]+[43+5*(i-8) for i in range(8,14)]; mv=[(7<<(3*i),pos5[i]-3*i) for i in range(14)]
    R5={q:A.relay(U[q],mv) for q in U}; lines={l for q in w for l in q}; off=sum(1<<pos5[l] for l in lines)
    end=A.mstep([(1,0,0,0,off,R5[0])]+[(4*c,0,0,0,off-(1<<pos5[l]),R5[q]) for q in W for l,c in w[q].items()],0)
    for q in R5: N_[R5[q]]=(('five',('vec',q) if q else ('one',)),[('lay5',U[q])])
    N_[end]=(('fin',),[('fin',R5[0])]+[('fin',R5[q]) for q in W]); A.ls=[l for l in range(14) if l in lines]; A.W=[list(q.items()) for q in w]
    A.G=[[[(z+1 if z>=0 else 0,c) for z,c in J.G[min(i,j)][max(i,j)].items() if c] for j in range(5)] for i in range(5)]
    stat={'Y':a-nm,'X':b-a,'W0':c0-b,'W':d0-c0,'weights':d1-d0,'end':A.st['m']-d1}
    return A,(Y,X0),end,lines,pos5,stat,info
