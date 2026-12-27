"""Writes the relation certificates Num/Rel/CD*, CL* ("one all|new INDICES") and CertMoves* ("moves")."""
import sys,json,time,store,os,re
sys.set_int_max_str_digits(0)
argv=sys.argv; sys.argv=['x','none']; sys.path.insert(0,'@W@/id/dec/relations'); sys.dont_write_bytecode=True
import emit as M
from emit import *
HERE='@W@/id/dec/red/'; OUT='@W@/repo/QED/FourLoop/SetOneD/Num/Rel/'
pt=lambda p:{(a,b):c for a,b,c in p}
num=lambda k,e:-sum(e[nl(k):])
def ext(k):
    sh=next(z for a,b,z in SEC[k]['moves'] if (a,b)==(3,3)); Tm={h:l for h,l in sh}
    V=[var(k,h) for h in range(NV)]; Ms=[mat(v) for v in V]; ls=[]
    for h in range(NV):
        l=conv(k,h,k,2,Tm.get(h,[])); X=[[(Ms[h][a][3] if b==3 else 0)+(Ms[h][3][b] if a==3 else 0) for b in R4] for a in R4]
        checkform(X,0,l,Ms,[v[0] for v in V]); assert l[3]==0; ls.append(l)
    return ls
def cert(C,REL,sg,S,deriv):
    """E: combination that is added (packed labels J). deriv: the state starts with den * (raw row of the derivative), den = S h q."""
    T=Tree(); q=pt(C['q']); E={}
    def ad(l,p,z):
        d=E.setdefault(l,{})
        for m,c in p.items():
            d[m]=d.get(m,0)+z*c
            if not d[m]: del d[m]
    for k,e,p in C['mast']: ad((k,tuple(e)),pt(p),1 if deriv else -1)
    if not deriv:
        for k,e,p in C['target']: ad((k,tuple(e)),pm(q,pt(p)),1)
    E={l:p for l,p in E.items() if p}; EJ=[]; den=None
    if deriv:
        _,k,e=C['name']; e=tuple(e); h=C['h']; den={m:c*h*S for m,c in q.items()}; N=sum(map(abs,den.values())); ls=ext(k)
        T.add((k,e),{},0)
        for i in range(NV):
            if e[i]: g=list(e); g[i]+=1; chk(g); expand(T,[ls[i]],pm(den,{(0,0):e[i]}),N*abs(e[i]),k,tuple(g))
    first=(C['name'][1],tuple(C['name'][2])) if C['name'][0]=='label' else None
    for (k,e),p in sorted(E.items(),key=lambda x:(x[0]!=first,key(*x[0]))):
        pj={m:Fr(c*S,2**num(k,e)) for m,c in p.items()}
        if any(c.denominator!=1 for c in pj.values()): return 'scale'
        pj={m:int(c) for m,c in pj.items()}; EJ.append((k,e,pj)); T.add((k,e),pj,sum(map(abs,pj.values())))
    mg={};sy={}
    for n,m in C['mult']:
        tag,h=REL[n]; m=pt(m)
        if not m: continue
        _,k,e,t=tag; e=tuple(e); f=2**num(k,e); ib=tag[0]=='ibp'; z=(sg if ib else -sg)*S*h; y={x:z*c for x,c in m.items()}
        if any(c%f for c in y.values()): return 'scale'
        y={x:c//f for x,c in y.items()}
        if ib: mg.setdefault((k,t),[]).append((e,y))
        else: sy.setdefault((k,tuple(range(nl(k))),t),[]).append((e,y))
    steps=[]
    for (k,t),v in sorted(mg.items()):
        i,j,ls=mv(k,t); o=[]
        for e,y in v:
            P,n=mulp(y); o.append((key(k,e),P))
            for h in range(NV):
                if e[h]: g=list(e); g[h]+=1; chk(g); expand(T,[ls[h]],pm(y,{(0,0):e[h]}),n*abs(e[h]),k,tuple(g))
            if i==j: T.add((k,e),pm(y,{(1,0):-1}),n)
        steps.append(('mov',(k,t),o))
    for (k,I,t),v in sorted(sy.items()):
        r=rt(k,I,t); o=[]
        for e,y in v:
            P,n=mulp(y); g,ls=image(r,e); o.append((key(k,e),key(r[1],g),P))
            T.add((k,e),pm(y,{(0,0):-1}),n); expand(T,ls,y,n,r[1],g)
        steps.append(('sym',(k,I,t),o))
    for k in sorted(SEC,key=lambda k:(-nl(k),-k)):
        gr={}
        for l in [l for l in T.all if l[0]==k and lost(*l)]: gr.setdefault(tuple(i for i in range(nl(k)) if l[1][i]>0),[]).append(l[1])
        for I,L in sorted(gr.items()):
            if RT[k,I,0][1] is None:
                for e in L: T.v[k,e]={}; T.n[k,e]=0
                steps.append(('zer',(k,I,0),[key(k,e) for e in sorted(L)]))
            else:
                r=rt(k,I,0); o=[]
                for e in sorted(L):
                    p,n=T.v[k,e],T.n[k,e]; T.v[k,e]={}; T.n[k,e]=0; g,ls=image(r,e); o.append((key(k,e),key(r[1],g))); expand(T,ls,p,n,r[1],g)
                steps.append(('sub',(k,I,0),o))
    if any(T.v.values()): return 'not zero'
    return EJ,steps,T,den
def compact(it,nm):
    """long numbers in hexadecimal; a long number which occurs again gets a name; short forms for the ends of a tree"""
    from collections import Counter
    it=[' '.join(y.split()) for y in it]
    cnt=Counter(x for y in it for x in re.findall(r'(?<![\w.])\d{25,}',y)); name={}; out=[]
    for y in it:
        for x in re.findall(r'(?<![\w.])\d{25,}',y):
            if cnt[x]>1 and len(x)>=60 and x not in name: name[x]=f'{nm}N{len(name)}'; out.append(wrap(f'def {name[x]} : ℕ := {hex(int(x))}'))
        y=re.sub(r'(?<![\w.])\d{25,}',lambda m:name.get(m[0]) or hex(int(m[0])),y)
        y=re.sub(r'\.nd (\d+) \(\.lf \1 0 0\) \(\.lf (\d+) 0 0\)',r'nd2 \1 \2',y); y=re.sub(r'\.nd (\d+) \(\.lf \1 0 0\)',r'ndl \1',y)
        out.append(wrap(y.replace(' by decide +kernel',' by~decide~+kernel')))
    return out
nmr=lambda a:'cr%d'%RT[a][0]; nmz=lambda a:'cz%d'%RT[a][0]; nmm=lambda a:'cm%d_%d'%a
def one(F,ix):
    P=json.load(open(ROOT+f'pilot/{F}.json')); C=P['certs'][ix]; REL={n:(t,h) for n,t,h in P['relations']}; t0=time.time()
    if C['name']=='word': tag='Word'; deriv=False
    else: deriv=C['name'][0]=='de'; tag=('D' if deriv else 'L')+str(C['name'][1])+'x'+''.join(map(str,C['name'][2][:nl(C['name'][1])]))
    res=None
    for S in (1,2,4,8,16):
        for sg in (1,-1):
            r=cert(C,REL,sg,S,deriv)
            if r=='scale': break
            if r!='not zero': res=r; break
        if res or r!='scale': break
    assert res,(tag,r,S); EJ,st,T,den=res
    D=max([P_[1]+2 for s in st if s[0] in('mov','sym') for *_,P_ in s[2]]+[m[0]+1 for _,_,p in EJ for m in p]+[m[0]+1 for m in (den or {(0,0):1})])
    W=T.maxn.bit_length()+1; it=[]; nm='C'+tag
    x=[]
    for t,a,o in st:
        for c in range(0,len(o),200):
            q=o[c:c+200]
            if t=='mov': x.append(f'.mov {nmm(a)} '+li(f'({k}, ⟨{p[0]}, {p[1]}, {p[2]}, {p[3]}⟩)' for k,p in q))
            elif t=='sym': x.append(f'.sym {nmr(a)} '+li(f'({k}, {l}, ⟨{p[0]}, {p[1]}, {p[2]}, {p[3]}⟩)' for k,l,p in q))
            elif t=='sub': x.append(f'.sub {nmr(a)} '+li(f'({k}, {l})' for k,l in q))
            else: x.append(f'.zer {nmz(a)} '+li(q))
    big=sum(len(p) for *_,p in EJ)>400; ps=[]
    for i,(k,e,p) in enumerate(EJ):
        if big and len(p)>20: it.append(wrap(f'def {nm}P{i} : List (ℕ × ℕ × ℤ) := '+polS(p))); ps.append(f'({key(k,e)}, {nm}P{i})')
        else: ps.append(f'({key(k,e)}, {polS(p)})')
    it.append(wrap(f'def {nm}E : List (ℕ × List (ℕ × ℕ × ℤ)) := '+li(ps)))
    if deriv: it.append(wrap(f'def {nm}Q : List (ℕ × ℕ × ℤ) := '+polS(den)))
    it+=treeDefs(f'{nm}T',sorted(key(*l) for l in T.all))
    parts=[[]];z=0
    for y in x:
        if (z+len(y)>60000 or len(parts[-1])>=int(os.environ.get('STEPS',60))) and parts[-1]: parts.append([]);z=0
        parts[-1].append(y);z+=len(y)
    for i,p in enumerate(parts): it.append(wrap(f'def {nm}S{i} : List (Stp prob) := '+li(p)))
    sm=f'{nm}S{len(parts)-1}'
    for i in reversed(range(len(parts)-1)): sm=f'{nm}S{i} ++ '+(sm if i==len(parts)-2 else f'({sm})')
    if deriv: it.append(wrap(f'theorem {nm} : checkD {W} {D} {nm}T sl{C["name"][1]} {key(C["name"][1],C["name"][2])} {nm}Q {nm}E ({sm}) = true := by~decide~+kernel'))
    else: it.append(wrap(f'theorem {nm} : check {W} {D} {nm}T {nm}E ({sm}) = true := by~decide~+kernel'))
    it=compact(it,nm)
    fs=[[]];n=0
    for y in it:
        c=y.count('\n')+2
        if n+c>1400 and fs[-1]: fs.append([]);n=0
        fs[-1].append(y);n+=c
    last='CertMoves'; doc=f"""# {'The derivative of a label' if deriv else 'The reduction of a label' if tag!='Word' else 'The reduction of the words'}: sector and powers {tag[1:].replace('x',', ')}

{'`%s`: a polynomial times `2 s` times the derivative is a combination of the\nold masters.'%nm if deriv else 'The combination `%sE` of labels vanishes.'%nm} The steps are the relations which show this."""
    for i,f in enumerate(fs):
        fn=nm if i==len(fs)-1 else f'{nm}_{i}'
        open(OUT+fn+'.lean','w').write(HEAD%(f'public import QED.FourLoop.SetOneD.Num.Rel.{last}\n',doc,'open QED.DimReg.GaussCert\n')+'\n\n'.join(f)+'\n\nend QED.FourLoop.QuenchedLoop.Num.Rel\n'); last=fn
    used={}
    for t,a,_ in st: used.setdefault('mov' if t=='mov' else 'zer' if t=='zer' else 'rt',set()).add(a)
    size=sum(map(len,it)); s=dict(name=C['name'],nm=nm,deriv=deriv,files=len(fs),size=size,W=W,D=D,labels=len(T.all),adds=T.ops,used=used,k=C['name'][1] if deriv else None,E=[key(k,e) for k,e,_ in EJ])
    store.dump(s,open(HERE+f'stat/{nm}.json','w')); print(nm,'sign',sg,'scale',S,'W',W,'D',D,'labels',len(T.all),'adds',T.ops,'kB',size//1000,'files',len(fs),'s',round(time.time()-t0,1),flush=True)
def moves():
    used={};ks=set()
    for f in sorted(os.listdir(HERE+'stat')):
        s=store.load(open(HERE+'stat/'+f,'r'))
        for t,a in s['used'].items(): used.setdefault(t,set()).update(a)
        if s['deriv']: ks.add(s['k'])
    it=['/-- A node of a tree with two empty leaves. -/\nabbrev nd2 (a b : ℕ) : T := .nd a (.lf a 0 0) (.lf b 0 0)',
        '/-- A node of a tree with an empty leaf on the left. -/\nabbrev ndl (a : ℕ) (t : T) : T := .nd a (.lf a 0 0) t']
    it+=[wrap(f'def sl{k} : Slp := ⟨{k}, true, {li(map(linS,ext(k)))}⟩') for k in sorted(ks)]
    for a in sorted(used.get('mov',())):
        i,j,ls=mv(*a); it.append(wrap(f'def {nmm(a)} : prob.Mov := ⟨⟨{a[0]}, {i}, {j}, {li(map(linS,ls))}⟩, by~decide~+kernel⟩'))
    for a in sorted(used.get('rt',())): it.append(wrap(f'def {nmr(a)} : prob.Route := ⟨{routeS(rt(*a))}, by~decide~+kernel⟩'))
    for a in sorted(used.get('zer',())): it.append(wrap(f'def {nmz(a)} : prob.Zer := ⟨{zerS(zer(*a))}, by~decide~+kernel⟩'))
    fs=[[]];n=0
    for y in it:
        c=y.count('\n')+2
        if n+c>1300 and fs[-1]: fs.append([]);n=0
        fs[-1].append(y);n+=c
    doc="""# Relations of the sectors

The changes of the momenta which give the relations by integration by parts (`cm`), the changes of
routing (`cr`), the vanishing labels (`cz`), each with its finite check, and the scaling of the
external momentum (`sl`)."""
    last='Sectors'; imp='public import QED.DimReg.GaussCert.Slope\n'
    for i,f in enumerate(fs):
        fn='CertMoves' if i==len(fs)-1 else f'CertMoves_{i}'
        open(OUT+fn+'.lean','w').write(HEAD%(imp+f'public import QED.FourLoop.SetOneD.Num.Rel.{last}\n',doc,'open QED.DimReg.GaussCert\n')+'\n\n'.join(f)+'\n\nend QED.FourLoop.QuenchedLoop.Num.Rel\n'); last=fn
    print('moves',{t:len(a) for t,a in used.items()},'files',len(fs),'kB',sum(map(len,it))//1000)
if __name__=='__main__':
    if argv[1]=='one':
        for ix in argv[3].split(','): one(argv[2],int(ix))
    else: moves()
