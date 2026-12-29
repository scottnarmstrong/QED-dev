"""lib11.py : common part: relations (k,i,j) as numbers for all sectors, changes of the momenta prepared for Lean and for the loader"""
import sys,math,collections,os
T0=((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/target/'); K2=((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/kernel/k2/')
def base(MAP=T0+'w/ad3.map',CERT=T0+'conv3/certificate.txt'):
    av=sys.argv; sys.argv=['x',CERT,MAP]; G={}
    exec(open(T0+'chk9.py').read().split("mode=0; ent=nr=nv=0")[0],G); sys.argv=av; return G
N=14
def rat_(c,P):
    for q in (1,2,3,4,6,9,12,8,16,18,24,27,36,48,54,72):
        z=c*q%P
        if z>P//2: z-=P
        if abs(z)<10**5: return z,q
    raise ValueError(c)
UP0=sum(2<<(8*b) for b in range(14))
def relation(G,f,ij):
    """list of segments of terms ('img',up,a,z) / ('own',c,[(a,z)]), cE, common factor q"""
    g,P=G['g'],G['P']; i,j=divmod(ij,5); t=collections.defaultdict(int)
    for a in range(N):
        for m,c in g(f,a,i,j):
            k=('own',a) if m==a else ((a,m),a); t[k]=(t[k]+c)%P
    t={k_:rat_(c,P) for k_,c in t.items() if c}; q=1
    for z,qq in t.values(): q=q*qq//math.gcd(q,qq)
    t={k_:z*(q//qq) for k_,(z,qq) in t.items()}
    own=[(a,z) for (k,a),z in t.items() if k=='own']; im=[('img',UP0+(1<<8*a)-((1<<8*k[1]) if k[1]<N else 0),a,z) for (k,a),z in t.items() if k!='own']
    L=[('own',4*q if i==j else 0,own)]+im; segs=[[]]; n=0
    for u in L:
        w=2 if u[0]=='own' else 1
        if n+w>20: segs.append([]); n=0
        segs[-1].append(u); n+=w
    return segs,(q if i==j else 0),q
def rsg(g,l):
    ln=[]; t=1
    for u in l: ln.append((t,u)); t+=2 if u[0]=='own' else 1
    n=t-1; lab=lambda t,up,c:((up<<16)+((32*g+t-1)<<133)+c)<<(192*t)
    o=sum(1<<(192*t) for t in range(n+1)); k=m=0; V=[]
    for t,u in ln:
        if u[0]=='img': k+=lab(t,u[1],0); m+=255<<(192*t)
        else: k+=lab(t,UP0,0)+lab(t+1,UP0,u[1]+(1<<190))
    for a in range(14):
        kp=kn=mp=mn=x=y=0; f=lambda t,z:abs(z)<<(192*t-16-8*a)
        for t,u in ln:
            if u[0]=='img':
                _,_,b,z=u
                if b==a:
                    if z<0: kp+=1<<(192*t+190)
                    else: kn+=1<<(192*t+190)
                    x+=f(t,z); y+=f(t,z)
            else:
                for b,z in u[2]:
                    if b!=a: continue
                    tp,tn=(t+1,t) if z<0 else (t,t+1); mp|=255<<(192*tp); mn|=255<<(192*tn); x+=f(tp,z); y+=f(tn,z)
        V.append((kp,mp,x,kn,mn,y))
    return n,(o,k,m,V)
def rn(G,f,ij):
    segs,cE,q=relation(G,f,ij); R=[rsg(g,l) for g,l in enumerate(segs)]; return max(2,max(n for n,_ in R)+1),cE,q,[r for _,r in R],segs
H=lambda z:('0x%x'%z if z>=10**6 else str(z))
def lean_rel(G,f,ij):
    st,cE,q,R,segs=rn(G,f,ij); nm='%d_%d'%(f,ij)
    c='['+', '.join('['+', '.join('.img %s %d (%d)'%(H(u[1]),u[2],u[3]) if u[0]=='img' else '.own %d [%s]'%(u[1],', '.join('(%d, %d)'%w for w in u[2])) for u in l)+']' for l in segs)+']'
    r='⟨%d, %d, [%s]⟩'%(st,cE,', '.join('⟨%s, %s, %s, [%s]⟩'%(H(o),H(k),H(m),', '.join('⟨%s⟩'%', '.join(map(H,v)) for v in V)) for o,k,m,V in R))
    i,j=divmod(ij,5)
    return f'def RC{nm} : List (List RelTerm) := {c}\ndef RR{nm} : RN := {r}\ntheorem RO{nm} : RelOk {f} {i} {j} RR{nm} :=\n  ⟨⟨{f}, by decide⟩, rfl, by decide, by decide, scal{f}.D, {q}, RC{nm}, by decide +kernel⟩\n'
def tbl_rel(G,f,ij):
    st,cE,q,R,_=rn(G,f,ij)
    return ' '.join(['%d'%(f*20+ij),str(st),str(cE),str(q),str(len(R))]+['%x %x %x '%(o,k,m)+' '.join('%x'%z for v in V for z in v) for o,k,m,V in R])
def forms(c):
    """the forms of a change at z = 1: for each variable a list (key in base 256, coefficient), ascending"""
    o=[]
    for e,g in c['gs']:
        d=collections.Counter()
        for i,z in g: d[0 if i<2 else 256**(i-2)]+=z
        o.append(sorted((k,z) for k,z in d.items() if z))
    return o
def prep(c,fam):
    """forms, l1, gb, grp of a change"""
    ls=c['ls']; gr=collections.defaultdict(int)
    for a,b in ls: gr[8*(b-a)]|=255<<(8*a+16)
    gr[0]|=((1<<24)-1)<<146; hit={b for _,b in ls}
    gb=(sum(6<<(8*b) for b in range(14) if b not in hit)|fam.index(c['k2'])<<112)<<16
    return forms(c),sum(256**a for a,_ in ls),gb,sorted(gr.items(),key=lambda t:(t[0]!=0,t[0]))
def lean_mv(nm,c,fam,chg):
    f,l1,gb,gr=prep(c,fam)
    fs='['+', '.join('['+', '.join('.%s %s %d'%('p' if z>0 else 'n',H(k<<64),abs(z)-1) for k,z in l)+']' for l in f)+']'
    g='['+', '.join('(%s, %d, %d)'%(H(m),max(s,0),max(-s,0)) for s,m in gr)+']'
    return f'def M{nm} : Mv := ⟨{chg.lean(c)},\n  {fs}, {H(l1)}, {H(gb)}, {g}⟩\ntheorem MO{nm} : MvOk famS M{nm} {fam.index(c["k"])} {fam.index(c["k2"])} :=\n  ⟨by decide +kernel, Prob.good (T := tabS{c["k2"]}) tabS{c["k2"]}_eq (by decide +kernel), by decide, by decide, by decide, by decide⟩\n'
def tbl_mv(ix,c,fam):
    f,l1,gb,gr=prep(c,fam)
    return ' '.join([str(ix),str(fam.index(c['k'])),str(fam.index(c['k2'])),'%x'%l1,'%x'%gb,str(len(gr))]+['%x %d'%(m,s) for s,m in gr]+[str(len(f))]+[' '.join([str(len(l))]+['%x %d'%u for u in l]) for l in f])

EL=[0,32,128,288,352]
def lean_pc(nm,c,fam):
    f,l1,gb,gr=prep(c,fam); ls=c['ls']
    row=lambda r:H(sum((z+128)<<e for z,e in zip(r,EL))); mat=lambda X:'['+', '.join(map(row,X))+']'
    inl={a for a,_ in ls}; f=[[] if a in inl else l for a,l in enumerate(f)]
    fs='['+', '.join('['+', '.join('.%s %s %d'%('p' if z>0 else 'n',H(k<<64),abs(z)-1) for k,z in l)+']' for l in f)+']'
    g='['+', '.join('(%s, %d, %d)'%(H(m),max(s,0),max(-s,0)) for s,m in gr)+']'
    ec='['+', '.join('(%d, %d)'%((128,128) if a in inl else (e+128,sum(z for i,z in l if i==1)+128)) for a,(e,l) in enumerate(c['gs']))+']'
    assert c['D']==1 and c['E']>0
    C='['+', '.join('['+', '.join(str(z+128) for z in r)+']' for r in c['C'])+']'
    return f'def P{nm} : PC := ⟨{c["k"]}, {c["k2"]}, {mat(c["X"])}, {mat(c["Y"])}, {"["+", ".join("(%d, %d)"%w for w in ls)+"]"}, {c["E"]}, {C}, {ec},\n  {fs}, {H(l1)}, {H(gb)}, {g}⟩\ndef M{nm} : Mv := P{nm}.mv\ntheorem MO{nm} : MvOk famS M{nm} {fam.index(c["k"])} {fam.index(c["k2"])} := P{nm}.mvOk (H := hdS{c["k"]}) (H\' := hdS{c["k2"]}) hdS{c["k"]}_eq hdS{c["k2"]}_eq rfl rfl rfl rfl (Eq.refl true)\n'
