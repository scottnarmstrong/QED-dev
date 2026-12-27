"""Writes the reductions of the words, Num/Red/: "one WORD" and then "moves" (the common move files)."""
import sys,json,os,re,time,ast
from math import gcd
sys.set_int_max_str_digits(0); sys.dont_write_bytecode=True
argv=sys.argv; sys.argv=['x','none']; import emit as M; from emit import *
NUM='@W@/repo/QED/FourLoop/SetOneD/Num/'; ST=ROOT+'relations/words/stat/'; os.makedirs(ST,exist_ok=True)
pt=lambda p:{(a,b):c for a,b,c in p}
def lean(w):
    """the data of the word in the Lean file: loop sector, powers, H"""
    s=open(NUM+f'WordData{w}.lean').read(); defs={m[1]:re.sub(r'\s+',' ',m[2]) for m in re.finditer(r'\ndef (\w+)[^\n]*?(?::=|where)\s+(.*?)(?=\n\n)',s,re.S)}
    r=defs['wordData']; f=lambda n:re.search(r'\b%s := (.*?)(?= \w+ := |$| \})'%n,r.replace('₀','0').replace('₁','1'))[1].strip().rstrip(',')
    val=lambda x: ast.literal_eval(x.replace('⟨','(').replace('⟩',')'))
    def get(x):
        x=x.strip('() '); o=[]
        for y in x.split('++'): o+=val(defs[y.strip()]) if y.strip() in defs else val(y)
        return o
    lp=f('loop'); lp=defs.get(lp,lp); return val(lp),val(f('den')),get(f('H'))
def small(vs):
    """one common factor out of the integer lists"""
    g=0
    for v in vs:
        for c in v: g=gcd(g,c)
        if g==1: break
    return g
def wroute(lines,dots,k):
    """from the sector of the word to the sector k with the same lines: the momenta are the same"""
    assert [[m,list(v)] for m,v in lines]==SEC[k]['lines'],k
    n=nl(k); V=[var(k,h) for h in range(NV)]; Ms=[mat(v) for v in V]; ms=[v[0] for v in V]; es=[('k',b) for b in range(n)]
    idx=[(a,b) for a in R4 for b in range(a,4)]
    for i,j in dots:
        X=mat((0,0,[2*(a==i) for a in R4],[1*(a==j) for a in R4])); A=[[Fr(Ms[h][a][b]) for h in range(NV)]+[Fr(2*(a==b==3)),Fr(X[a][b])] for a,b in idx]; piv=[]; r=0
        for c in range(NV+1):
            p=next((t for t in range(r,10) if A[t][c]),None)
            if p is None: continue
            A[r],A[p]=A[p],A[r]; z=A[r][c]; A[r]=[x/z for x in A[r]]
            for t in range(10):
                if t!=r and A[t][c]: y=A[t][c]; A[t]=[a-y*b for a,b in zip(A[t],A[r])]
            piv.append(c); r+=1
        assert r==10 and all(A[t][-1].denominator==1 for t in range(10)); x=[int(A[t][-1]) for t in range(10)]
        l=lin(enumerate(x[:9]),x[9]); l=lin(l[0],l[1],-sum(c*ms[b] for b,c in l[0])); checkform(X,0,l,Ms,ms); es.append(('l',l))
    I=[[int(a==b) for b in R4] for a in R4]; I3=[r[:3] for r in I[:3]]
    return 44,k,es,list(range(n)),I,I3,[(v[2],v[3]) for v in V]
def losts(T):
    """the steps that remove the labels with lost lines, sectors with more lines first"""
    steps=[]
    for k_ in sorted(SEC,key=lambda k:(-nl(k),-k)):
        gr={}
        for l in [l for l in T.all if l[0]==k_ and lost(*l) and T.v[l]]: gr.setdefault(tuple(i for i in range(nl(k_)) if l[1][i]>0),[]).append(l[1])
        for I,Ls in sorted(gr.items()):
            if RT[k_,I,0][1] is None:
                for e in Ls: T.v[k_,e]={}; T.n[k_,e]=0
                steps.append(('zer',(k_,I,0),[key(k_,e) for e in sorted(Ls)]))
            else:
                r_=rt(k_,I,0); o=[]
                for e in sorted(Ls):
                    p,n=T.v[k_,e],T.n[k_,e]; T.v[k_,e]={}; T.n[k_,e]=0; g_,ls=image(r_,e); o.append((key(k_,e),key(r_[1],g_))); expand(T,ls,p,n,r_[1],g_)
                steps.append(('sub',(k_,I,0),o))
    return steps
def wcert(w):
    P=json.load(open(ROOT+f'relations/words/{w}.json')); C,=P['certs']; REL={n:(t,h) for n,t,h in P['relations']}; (L,lines,dots),den,H=lean(w); assert L==3
    k=P['words'][0]['sector']; assert den==P['words'][0]['powers'][:len(den)],(den,P['words'][0]['powers']); r=wroute(lines,dots,k); e0=tuple(den)+(0,)*(NV-len(den))
    X=Tree(); tg=[]
    for nm,c in H:
        p={}
        for z,v in c: m=(v.count(10),v.count(9)); assert set(v)<={9,10}; p[m]=p.get(m,0)+z*2**(4-sum(nm))
        nn=sum(abs(z)*2**(4-sum(nm)) for z,_ in c); ls=[]
        for h,x in enumerate(nm): ls+=[r[2][len(lines)+h][1]]*x
        tg.append((p,nn,ls)); expand(X,ls,p,nn,k,e0)
    num=lambda k,e: -sum(e[nl(k):]); losts(X)
    Tt={l:p for l,p in X.v.items() if p}; Dt={(k_,tuple(e)):{m:Fr(c,2**num(k_,e)) for m,c in pt(p).items()} for k_,e,p in C['target']}; Dt={l:p for l,p in Dt.items() if p}
    assert set(Tt)==set(Dt),('labels of the target',len(Tt),len(Dt)); l=next(iter(Tt)); m=next(iter(Tt[l])); F=Fr(Dt[l][m])/Tt[l][m]
    assert all({m:F*c for m,c in Tt[l].items()}==Dt[l] for l in Tt),'target'
    print(w,'the target of the data is',F,'times 16 H, exactly; labels',len(Tt),flush=True)
    q={m:F*c for m,c in pt(C['q']).items()}; E={}
    for k_,e,p in C['mast']:
        d=E.setdefault((k_,tuple(e)),{})
        for m,c in pt(p).items(): d[m]=d.get(m,0)+Fr(c,2**num(k_,e))
    mu=[]
    for n,m in C['mult']:
        tag,h=REL[n]; f=2**num(tag[1],tag[2]); m={x:Fr(h*c,f) for x,c in pt(m).items() if c}
        if m: mu.append((tag,m))
    allv=[q]+list(E.values())+[m for _,m in mu]; dn=1
    for p in allv:
        for c in p.values(): dn=dn*c.denominator//gcd(dn,c.denominator)
    S=Fr(dn); g=0
    for p in allv:
        for c in p.values(): g=gcd(g,int(c*S))
    S/=g; ii=lambda p:{m:int(c*S) for m,c in p.items() if c}; q=ii(q); E={l:ii(p) for l,p in E.items() if ii(p)}
    A=max(a for a,_ in q)+1; nq=sum(map(abs,q.values()))
    for sg in (1,-1):
        T=Tree()
        for p,nn,ls in tg: expand(T,ls,pm(q,p),nq*nn,k,e0)
        for l,p in E.items(): T.add(l,{m:-c for m,c in p.items()},sum(map(abs,p.values())))
        mg={};sy={}
        for tag,m in mu:
            _,k_,e,t=tag; e=tuple(e); y=ii(m)
            if tag[0]=='ibp': mg.setdefault((k_,t),[]).append((e,{x:sg*c for x,c in y.items()}))
            else: sy.setdefault((k_,tuple(range(nl(k_))),t),[]).append((e,{x:-sg*c for x,c in y.items()}))
        steps=[]; deg=max(max(a for a,_ in q)+max(a for p,*_ in tg for a,_ in p)+1,max(a for p in E.values() for a,_ in p)+1)
        for (k_,t),v in sorted(mg.items()):
            i,j,ls=mv(k_,t); o=[]
            for e,y in v:
                P_,n=mulp(y); o.append((key(k_,e),P_)); deg=max(deg,P_[1]+2)
                for h in range(NV):
                    if e[h]: g_=list(e); g_[h]+=1; chk(g_); expand(T,[ls[h]],pm(y,{(0,0):e[h]}),n*abs(e[h]),k_,tuple(g_))
                if i==j: T.add((k_,e),pm(y,{(1,0):-1}),n)
            steps.append(('mov',(k_,t),o))
        for (k_,I,t),v in sorted(sy.items()):
            r_=rt(k_,I,t); o=[]
            for e,y in v:
                P_,n=mulp(y); deg=max(deg,P_[1]+2); g_,ls=image(r_,e); o.append((key(k_,e),key(r_[1],g_),P_)); T.add((k_,e),pm(y,{(0,0):-1}),n); expand(T,ls,y,n,r_[1],g_)
            steps.append(('sym',(k_,I,t),o))
        steps+=losts(T)
        if not any(T.v.values()): break
        print('sign',sg,'does not close, labels left',sum(1 for p in T.v.values() if p),flush=True)
    else: raise Exception('not zero')
    a1=max(a for p,*_ in tg for a,_ in p); D=max(deg,A+a1); W=T.maxn.bit_length()+1
    print(w,'sign',sg,'labels',len(T.all),'steps',{t:sum(len(s[2]) for s in steps if s[0]==t) for t in('mov','sym','sub','zer')},'adds',T.ops,'W',W,'D',D,'A',A,flush=True)
    return dict(w=w,k=k,r=r,key=key(k,e0),q=q,E=E,steps=steps,labels=sorted(key(*l) for l in T.all),W=W,D=D,A=A,lines=lines)
nmr=lambda a:'r%d'%RT[a][0]; nmz=lambda a:'z%d'%RT[a][0]; nmm=lambda a:'m%d_%d'%tuple(a)
def hx(n): d=str(n); h=hex(n); return h if len(h)<len(d) else d
mu4=lambda p:f'⟨{p[0]}, {p[1]}, {p[2]}, {hx(p[3])}⟩'
def head(imp,doc,op): return HEAD.replace('namespace QED.FourLoop.QuenchedLoop.Num.Rel\n','')%(''.join(f'public import QED.{x}\n' for x in imp),doc,op)
def write(nm,imp,doc,ns,items):
    s=head(imp,doc,'open QED.DimReg.GaussCert QED.FourLoop.QuenchedLoop.Num.Rel\n')+f'namespace QED.FourLoop.QuenchedLoop.Num.{ns}\n\n'+'\n\n'.join(items)+f'\n\nend QED.FourLoop.QuenchedLoop.Num.{ns}\n'
    assert s.count('\n')<1500,(nm,s.count('\n')); open(NUM+nm+'.lean','w').write(s); return len(s)
def split(items,lim=1300):
    fs=[[]];n=0
    for x in items:
        c=x.count('\n')+2
        if n+c>lim and fs[-1]: fs.append([]);n=0
        fs[-1].append(x);n+=c
    return fs
def one(w):
    t0=time.time(); R=wcert(w); ns='W'+w; it=[]; ps=[]; used={'mov':set(),'rt':set(),'zer':set()}
    it.append('/-- The common factor of the reduction. -/\n'+wrap('def redQ : List (ℕ × ℕ × ℤ) := '+polS(R['q'])))
    for i,(l,p) in enumerate(sorted(R['E'].items(),key=lambda x:key(*x[0]))):
        if len(p)>20: it.append(f'/-- A coefficient of the reduction. -/\n'+wrap(f'def redP{i} : List (ℕ × ℕ × ℤ) := '+polS(p))); ps.append(f'({key(*l)}, redP{i})')
        else: ps.append(f'({key(*l)}, {polS(p)})')
    it.append('/-- **The right side of the reduction**: labels of the 44 sectors and coefficients. -/\n'+wrap('def redE : List (ℕ × List (ℕ × ℕ × ℤ)) := '+li(ps)))
    it+=['/-- Labels of the check. -/\n'+x for x in treeDefs('redT',R['labels'])]
    x=[]
    for t,a,o in R['steps']:
        used['mov' if t=='mov' else 'zer' if t=='zer' else 'rt'].add(tuple(a))
        for c in range(0,len(o),200):
            q=o[c:c+200]
            if t=='mov': x.append(f'.mov {nmm(a)} '+li(f'({k}, {mu4(p)})' for k,p in q))
            elif t=='sym': x.append(f'.sym {nmr(a)} '+li(f'({k}, {l}, {mu4(p)})' for k,l,p in q))
            elif t=='sub': x.append(f'.sub {nmr(a)} '+li(f'({k}, {l})' for k,l in q))
            else: x.append(f'.zer {nmz(a)} '+li(q))
    parts=[[]];z=0
    for y in x:
        if (z+len(y)>60000 and parts[-1]) or len(parts[-1])>=60: parts.append([]);z=0
        parts[-1].append(y);z+=len(y)
    for i,p in enumerate(parts): it.append('/-- Steps of the check. -/\n'+wrap(f'def redS{i} : List (Stp prob) := '+li(p)))
    fs=split(it); size=0; open_='open WordMoves\n\n'
    own=[set(re.findall(r'^def (\w+)','\n'.join(f),re.M)) for f in fs]
    need=[sorted(j for j in range(len(fs)) if j!=i and own[j]&set(re.findall(r'\bred\w+','\n'.join(f)))) for i,f in enumerate(fs)]
    assert all(j<i for i,v in enumerate(need) for j in v),need
    for i,f in enumerate(fs): f[0]=open_+f[0]; size+=write(f'Red/Data{w}_{i}',['FourLoop.SetOneD.Num.Red.Moves']+[f'FourLoop.SetOneD.Num.Red.Data{w}_{j}' for j in need[i]],f'''# The word {w}: data of its reduction, part {i}

The common factor `redQ`, the right side `redE`, the labels `redT` and the steps `redS` of the
check.''',ns,f)
    D0,C0=span([v for _,v in R['lines']]); sm=' ++ '.join(f'redS{i}' for i in range(len(parts)))
    thm=[wrap(f'/-- The scalar products of the word in the variables of the sector {R["k"]}. -/')+'\n'+wrap(f'def redR : Route := {routeS(R["r"])}'),
f'theorem redOK : wordData.redOK redR {R["key"]} = true := by decide +kernel',
wrap(f'theorem redC : checkT {R["W"]} {R["D"]} {R["A"]} redT {R["key"]} redQ (wordData.redTerms redR) redE ({sm}) = true := by~decide~+kernel'),
f'''/-- **The reduction of the word {w}**: `16 q` times its function `H` at the momentum `s` is a
combination of values of labels of the 44 sectors. -/
theorem reduction {{d s : ℝ}} (hd : d ∈ Dims) (hs : 0 < s) : 16 * evL redQ d s *
    wordData.top.val d s = (combOf sectors false redE).val d s :=
  WordData.reduction redOK (D₀ := {D0})
    (A₀ := {li(map(li,C0))})
    (by decide +kernel)
    (j := {R["k"]}) (by decide +kernel) fams{R["k"]} (by decide +kernel) (by decide +kernel) redC hd hs''']
    size+=write(f'Red/Red{w}',['FourLoop.SetOneD.Num.WordRel',f'FourLoop.SetOneD.Num.WordData{w}']+[f'FourLoop.SetOneD.Num.Red.Data{w}_{i}' for i in range(len(fs))],f'''# The word {w}: reduction

The function `H` of the word at the momentum `s` as a combination of values of labels of the 44
sectors.''',ns,thm)
    s=open(NUM+f'Red/Red{w}.lean').read().replace('open QED.DimReg.GaussCert ','open QED.DimReg.GaussCert QED.Algebra.CompactCert '); open(NUM+f'Red/Red{w}.lean','w').write(s)
    json.dump(dict(word=w,k=R['k'],W=R['W'],D=R['D'],files=len(fs)+1,bytes=size,left=[[k,list(e),len(p)] for (k,e),p in sorted(R['E'].items())],used={k:[list(map(lambda z:list(z) if isinstance(z,tuple) else z,a)) for a in sorted(v)] for k,v in used.items()}),open(ST+w+'.json','w'))
    print(w,'files',len(fs)+1,'bytes',size,'right side',[(k,''.join(map(str,e)),len(p)) for (k,e),p in sorted(R['E'].items())],'%.0fs'%(time.time()-t0),flush=True)
def moves():
    u={'mov':set(),'rt':set(),'zer':set()}
    for f in sorted(x for x in os.listdir(ST) if x.endswith(".json")):
        for t,v in json.load(open(ST+f))['used'].items(): u[t]|={tuple(tuple(z) if isinstance(z,list) else z for z in a) for a in v}
    it=[]
    for a in sorted(u['mov']): i,j,ls=mv(*a); it.append(wrap(f'def {nmm(a)} : prob.Mov := ⟨⟨{a[0]}, {i}, {j}, {li(map(linS,ls))}⟩, by~decide~+kernel⟩'))
    for a in sorted(u['rt']): it.append(wrap(f'def {nmr(a)} : prob.Route := ⟨{routeS(rt(*a))}, by~decide~+kernel⟩'))
    for a in sorted(u['zer']): it.append(wrap(f'def {nmz(a)} : prob.Zer := ⟨{zerS(zer(*a))}, by~decide~+kernel⟩'))
    fs=split(it); doc='''

The changes of the momenta which give the relations by integration by parts (`m`), the changes of
routing (`r`) and the vanishing labels (`z`) of the reductions of the words, each with its finite
check.'''
    for i,f in enumerate(fs): write(f'Red/Moves{i}',['FourLoop.SetOneD.Num.Rel.Sectors'],f'# Relations of the sectors, part {i}'+doc,'WordMoves',f)
    open(NUM+'Red/Moves.lean','w').write(HEAD.split('@[expose]')[0]%(''.join(f'public import QED.FourLoop.SetOneD.Num.Red.Moves{i}\n' for i in range(len(fs))),'# Relations of the sectors'+doc))
    print('moves',{k:len(v) for k,v in u.items()},'files',len(fs))
if __name__=='__main__':
    os.makedirs(NUM+'Red',exist_ok=True)
    one(argv[2]) if argv[1]=='one' else moves()
