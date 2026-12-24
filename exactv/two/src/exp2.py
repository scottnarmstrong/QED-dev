"""densities.txt -> JSON in the format of SetEThmRDefs.  usage: exp2.py '<section>' <family> <rays file> <out>
Terms keep the order and the atoms of densities.txt; the product of the U is multiplied out; sign*c goes into the numerators."""
import re,sys,json,math,os
from flint import fmpq_mpoly_ctx,Ordering,fmpq
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','at'))
from van import lead
from pol import pmul,padd
def section(fn,name):
    L=open(fn).read().split('\n'); i=L.index('## '+name)+1; T=[]
    while i<len(L) and L[i] and not L[i].startswith('##'):
        m=re.match(r"(\w+) sign (-?\d+) c (\S+) nu (.*)$",L[i].strip()); g=lambda k,t:(L[i+k].strip().startswith(t) or sys.exit('format')) and L[i+k].strip()[len(t):].strip()
        T.append(dict(name=m[1],sign=int(m[2]),c=fmpq(*map(int,(m[3]+'/1').split('/')[:2])),nu=eval(m[4]),U=g(1,'U:').split(' ; '),E=g(2,'E:'),v=eval(g(3,'vars:')),M=g(4,'M:'))); i+=5
    return T
def frac(s):
    """'(num)/(den)' or '(num)' -> pair of strings; top-level brackets"""
    k=0
    for i,ch in enumerate(s):
        k+=(ch=='(')-(ch==')')
        if k==0: a,b=s[1:i],s[i+1:]; break
    return a,(b[2:-1] if b else '1')
def pieces(s):
    out=[];k=0;q=0
    for i,ch in enumerate(s):
        k+=(ch=='(')-(ch==')')
        if k==0 and s[i:i+3]==' + ': out.append(s[q:i]); q=i+3
    return [frac(x) for x in out+[s[q:]]]
if __name__=='__main__':
    sec,fam,rf,out=sys.argv[1:5]; HERE=os.path.dirname(os.path.abspath(__file__)); T=section(os.path.join(HERE,'..','inp','m3','densities.txt'),sec)
    LN=list(T[0]['nu']); n=len(LN); assert all(t['nu']==T[0]['nu'] for t in T); VN=['r00','r01','r11','y0','y1','K1']
    R=fmpq_mpoly_ctx.get(LN,Ordering.degrevlex); A=fmpq_mpoly_ctx.get(VN+['d'],Ordering.degrevlex)
    pol=lambda s,C:C.constant(0)+eval(re.sub(r'(?<![\w.])(\d+)/(\d+)',r'fmpq(\1,\2)',s).replace('^','**'),{'fmpq':fmpq,**dict(zip(C.names(),C.gens()))})
    D=lambda p:tuple(sorted((tuple(map(int,e)),int(c)) for e,c in p.to_dict().items()))
    P=[];AT=[];AN=[];X=[]
    def pi(p):
        k=D(p); assert all(c>0 for _,c in k)
        if k not in P: P.append(k)
        return P.index(k)
    L=1
    for t in T:
        t['m']=pol(t['M'],A); t['f']=t['c']*t['sign']
        for c in t['m'].to_dict().values(): L=math.lcm(L,int((c*t['f']).q))
    for t in T:
        U=R.constant(1)
        for s in t['U']: U*=pol(s,R)
        u=pi(U); ex=[[pi(pol(a,R)),pi(pol(b,R))] for a,b in pieces(t['E'])]; am={}
        for k,s in t['v'].items():
            a,b=frac(s); a=pol(a,R); sg=1
            if all(c<0 for c in a.to_dict().values()): a=-a; sg=-1     # atoms get positive numerators; the sign goes into the coefficients (needed: leading atoms are compared without sign)
            t.setdefault('sg',{})[VN.index(k)]=sg; q=(D(a),pi(pol(b,R)))
            if q not in AT: AT.append(q); AN.append(('-' if sg<0 else '')+k+'@'+t['name'])
            am[VN.index(k)]=AT.index(q)
        num={}
        for e,c in t['m'].to_dict().items():
            e=list(map(int,e)); k=tuple((am[i],e[i]) for i in range(len(VN)) if e[i]); c=c*math.prod(t['sg'][i]**e[i] for i in range(len(VN)) if e[i]); z=num.setdefault(k,{}); z[e[-1]]=z.get(e[-1],0)+c*t['f']*L
        X.append(dict(name=t['name'],u=u,ex=ex,num=[[[int(co.get(j,0)) for j in range(max(co)+1)],[list(p) for p in m]] for m,co in num.items()]))
    used={a for x in X for m in x['num'] for a,_ in m[1]}; dropped=[AN[i] for i in range(len(AT)) if i not in used]
    ren={a:i for i,a in enumerate(sorted(used))}
    for x in X:
        for m in x['num']: m[1]=[[ren[a],k] for a,k in m[1]]
    AT=[AT[a] for a in sorted(used)]; AN=[AN[a] for a in sorted(used)]
    needP=sorted({x['u'] for x in X}|{i for x in X for e in x['ex'] for i in e}|{a[1] for a in AT}); rp={p:i for i,p in enumerate(needP)}
    for x in X: x['u']=rp[x['u']]; x['ex']=[[rp[a],rp[b]] for a,b in x['ex']]
    AT=[(a,rp[b]) for a,b in AT]; P=[P[p] for p in needP]
    RR=[]
    for w in [tuple(map(int,l.split())) for l in open(rf)]:
        lp=[lead(dict(p),w) for p in P]; la=[lead(dict(a[0]),w) for a in AT]; dt=lambda e:sum(x*y for x,y in zip(e,w)); rep=[];reps=[]
        for i,a in enumerate(AT):
            if la[i][1]==lp[a[1]][1]: rep.append(0); continue
            for r in reps:
                if pmul(la[i][1],lp[AT[r][1]][1])==pmul(la[r][1],lp[a[1]][1]): rep.append(r+1); break
            else: rep.append(i+1); reps.append(i)
        cls=[]
        for i,x in enumerate(X):
            if any(lp[a][0]<lp[b][0] for a,b in x['ex']): continue
            p,q={},{(0,)*n:1}
            for a,b in x['ex']:
                if lp[a][0]==lp[b][0]: p=padd(pmul(p,lp[b][1]),pmul(lp[a][1],q)); q=pmul(q,lp[b][1])
            for c in cls:
                if c[0]==lp[x['u']][1] and pmul(p,c[2])==pmul(c[1],q): c[3].append(i); break
            else: cls.append([lp[x['u']][1],p,q,[i]])
        RR.append(dict(v=list(w),oP=[z[0] for z in lp],ms=[sum(1<<i for i,(e,_) in enumerate(p) if dt(e)==lp[k][0]) for k,p in enumerate(P)],oN=[z[0] for z in la],rep=rep,cls=[c[3] for c in cls]))
    J=dict(family=fam,lines=LN,scale=L,atomnames=AN,P=[[[list(e),c] for e,c in p] for p in P],atoms=[[[[list(e),c] for e,c in a],b] for a,b in AT],nu=[T[0]['nu'][l] for l in LN],terms=X,rays=RR,source='densities.txt, section "%s"'%sec,atoms_not_needed=dropped)
    json.dump(J,open(out,'w'),separators=(',',':')); print(fam,'scale',L,'#P',len(P),'#atoms',len(AT),'dropped',dropped,'terms',[(x['name'],len(x['num'])) for x in X],'rays',len(RR),os.path.getsize(out),'bytes')
