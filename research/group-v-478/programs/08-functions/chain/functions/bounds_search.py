"""bounds_search.py LIST.ix OUTDIR [NPROC] [LIMIT] [ids ...]: explicit bounds for all t > 0 (FnBnd of EndExplicit.lean) for the functions of a list.
Writes OUTDIR/<id>.txt (certificate as in EndBound<j>.lean), OUTDIR/<id>.json (method, electrons or shift, B) and OUTDIR/families.json (17 hosts, then one family for each product 2 v.w). One process for each function; LIMIT seconds for each method.
 shell      shellBnd_of_row, families of the hosts                    |F| <= B
 shift      shellBnd_of_row with shifted loop momenta (shiftSecs)     |F| <= B
 edge       edgeBnd_of_row, two electrons lowered by one half         t |F| <= B near 0
 edge shift the same with shifted loop momenta: no theorem in the library
 num        numBnd_of_row, one numerator v.w                          |F| <= B max(1, |1 - t|)
 num shift  numBnd_of_shift
 paper two  two numerators (kind Q): certificate of the kind NumTwo; no theorem on the mass shell in the library"""
import sys,os,json,itertools,time,signal,re,multiprocessing as mp
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
A=sys.argv; LIST,OUT=A[1],A[2].rstrip('/')+'/'; NP=int(A[3]) if len(A)>3 else 1; LIM=int(A[4]) if len(A)>4 else 100; IDS=set(map(int,A[5:])); sys.argv=['x','1']
sys.path.insert(0,((os.getenv('QED_WORK') or os.getcwd()) + '/plans/ivm/bounds'))
import lab,gen as G,num_gen,fast_num,fast_plain,mean,numpy as np
from math import factorial,prod
def parse(tok,L):
    """0+1-10 -> (0,1,-1,0), as in pilot3/src/numbound.py"""
    v=[]; i=0
    while i<len(tok):
        if tok[i]=='0': v.append(0); i+=1
        else: v.append(int(tok[i:i+2])); i+=2
    assert len(v)==L; return tuple(v)
q,Dd=1,1000; os.makedirs(OUT,exist_ok=True)
HOST=json.load(open(((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/set3/ends/bounds/families.json')))['fam'][:17]
T=[l.split() for l in open(LIST) if l.strip() and l[0]!='#']; FAM=[[tuple(x) for x in s] for s in HOST]; new=[]; J=[]
for t in T:
    f=int(t[2]); nu=[int(x) for x in t[6].split(',')]; assert not any(nu[11:])
    if t[4]!='0':
        v,w=[parse(x,4) for x in t[7].split('.')]; k=(f,v,w)
        if k not in new: new.append(k); FAM.append(FAM[f][:11]+[(0,0,[2*x for x in v]+[0],list(w)+[0])]+FAM[f][12:])
        f=17+new.index(k); nu[11]={'C':-1,'Q':-2}[t[4]]
    J.append((int(t[0]),f,nu,int(t[8]),t[4]))
SH=sorted(itertools.product((-1,0,1),repeat=4),key=lambda c:sum(map(abs,c)))
VAR=[int(x) for x in os.environ.get('VARIANTS','0 1 2 3').split()]      # the changes of the variants stay: only in rising order
class Stop(Exception): pass
def alarm(*a): raise Stop()
def put(f,S): lab.SEC[f]=[tuple(x[:3]) for x in S]; G.SEC[f]=lab.SEC[f]; num_gen.FULL[f]=[tuple(x) if len(x)>3 else tuple(x)+([0]*5,) for x in S]; fast_num.FULL[f]=num_gen.FULL[f]
def shifted(f,c,on):
    """the family after k -> k + c p, None if a line of the label gets a form that is not allowed; lines that the label does not use may become massive without p"""
    o=[]
    for a,(A,B,u,v) in enumerate(FAM[f]):
        g=lambda w:list(w[:4])+[w[4]+sum(x*y for x,y in zip(c,w[:4]))]
        if a>10: o.append((A,B,g(u),g(v))); continue
        w=g(u); s=-1 if w[4]<0 else 1; w=[s*x for x in w]
        if A and w[4]==0: A,B=0,1
        if not (w[4]==0 or (B==0 and A==w[4]**2)):
            if a in on: return None
            A,B,w=0,1,w[:4]+[0]
        if a in on and w[4]>1: return None
        o.append((A,B,w,w))
    return o
def plain(f,n,on):
    r=G.label(f,n,q,Dd)
    if r is None: return None
    x=fast_plain.plain(f,n,q,Dd,r[4],max(4*r[3],64),0,(6,5,4)); return None if isinstance(x,str) else x[1]
src=open(fast_num.__file__).read()
for a,b in (("h=[2*n[i] for i in on]; F=Forms(V)","h=[2*n[i]-(i in PAIR) for i in on]; F=Forms(V)"),("B=-(-((Dd*Dd+2*q*Dd+4*q*q)*2*tot)//(Dd*Dd*UNIT*fac*den))","B=-(-(tot*2**sum(n[i] for i in on))//(UNIT*fac*2**10))"),("fct=2*(Dd*Dd+2*q*Dd+4*q*q)/(Dd*Dd)","fct=2.**(sum(n[i] for i in on)-10)")): assert src.count(a)==1; src=src.replace(a,b)
P={'__file__':fast_num.__file__,'__name__':'pairs'}; exec(compile(src,'pairs','exec'),P)
def edge(f,n,on,S):
    """two electrons lowered by one half"""
    kind=['e' if S[a][2][4] else ('h' if S[a][1] else 'p') for a in on]; V=np.array([S[a][2] for a in on]); el=[a for a in on if S[a][2][4]]; best=None
    for x,y in sorted(itertools.combinations(el,2),key=lambda p:-min(n[p[0]],n[p[1]])-n[p[0]]-n[p[1]]):
        h=[2*n[a]-(a in (x,y)) for a in on]
        try: cs=G.cert(V,kind,h,[(2*Dd-q,Dd),(2*Dd+q,Dd)])
        except Stop:
            if best: break      # the time is over: the best pair so far
            raise
        except Exception: cs=None
        if not cs: continue
        B=sum(k[0] for k in cs)/G.UNIT/prod(factorial(n[a]-1) for a in on)*2.**(sum(n)-1-8)/2
        if best is None or B<best[0]: best=(B,(x,y),cs)
        if B<1e13: break
    if best is None: return None
    B,p,cs=best; P['PAIR']=p; P['FULL'][f]=num_gen.FULL[f]; x=P['fastlab'](f,n,q,Dd,[('()',[c[1]]) for c in cs],4*B,0,(6,5,4))
    return None if isinstance(x,str) else (x[1],p)
TERMS=60      # largest number of merged terms; 1500 for squares
def pick(s,ops):
    for l,x in sorted(((num_gen.merT(s.m,l),x) for x,l in ops),key=lambda a:len(a[0])):
        if len(l)>TERMS: break
        v=s.lst(l,None,True)
        if v is not None: return (v,x,max(1,len(l)))
    return None
def br(V,kind,h,Ds,ci,sgn,asgs,bs,cov,T=None,j0=None,**k):
    r=G.region(V,kind,h,Ds,ci,sgn,asgs[:12],bs,cov,T,j0); return r and (r[0],r[1],r[2],0.,r[4])
ORIG=(num_gen.Region.pick,mean.best_region,num_gen.numlabel.__code__)
def variant(k):
    """0: as it is; 1: the first choice that works; 2: also few assignments; 3: each region with its own assignment"""
    if k==1: num_gen.Region.pick=pick
    if k==2: mean.best_region=br
    if k==3:
        s=open(num_gen.__file__).read()
        for a,b in (('if add(Region(V,kind,h,q,Dd,sgn,asgs,bs,cov)): continue','if any(add(Region(V,kind,h,q,Dd,sgn,[a_],bs,cov)) for a_ in asgs[:40]): continue'),('all(add(Region(V,kind,h,q,Dd,sgn,asgs,bs,cov,[i for i in T if i!=j],j)) for j in T)','all(any(add(Region(V,kind,h,q,Dd,sgn,[a_],bs,cov,[i for i in T if i!=j],j)) for a_ in asgs[:40]) for j in T)')): assert s.count(a)==1; s=s.replace(a,b)
        full=list(num_gen.FULL); exec(compile(s,num_gen.__file__,'exec'),num_gen.__dict__); num_gen.Region.pick=pick; mean.best_region=br; num_gen.FULL[:]=full
def num(f,n):
    r=num_gen.numlabel(f,n,q,Dd)
    if isinstance(r,str): return None
    x=fast_num.fastlab(f,n,q,Dd,fast_num.old(r[1]),1e16,0); return None if isinstance(x,str) else x[1]
Bof=lambda t:int(re.match(r'⟨0x[0-9a-f]+, \[[^\]]*\], \[[^\]]*\], \d+, (\d+),',t)[1])
def one(j):
    i,f,n,conv,kind=j; on=[a for a in range(11) if n[a]>0]; signal.signal(signal.SIGALRM,alarm); t0=time.time(); note=[]
    lab.SEC[:]=[[tuple(x[:3]) for x in s] for s in FAM]; G.SEC[:]=lab.SEC; num_gen.FULL[:]=[list(s) for s in FAM]; fast_num.FULL[:]=num_gen.FULL
    def go(name,fun):
        signal.alarm(LIM)
        try: r=fun()
        except Stop: note.append(name+': time'); r=None
        except Exception as e: note.append(name+': '+repr(e)[:80]); r=None
        finally: signal.alarm(0)
        return r
    def shifts(fun):
        """the shift with the smallest number; stops after 12 that work"""
        best=None; ok=0; end=time.time()+LIM
        for c in SH[1:]:
            if time.time()>end-1 or ok>=12: break
            S=shifted(f,c,on)
            if S is None: continue
            put(f,S)
            try: r=fun(S)
            except Stop: break
            except Exception: r=None
            if r:
                ok+=1; t=r if isinstance(r,str) else r[0]
                if best is None or Bof(t)<Bof(best[0]): best=(t,c,None if isinstance(r,str) else r[1])
        return best
    res=None
    if kind=='0' and conv:
        t=go('shell',lambda:plain(f,n,on)); res=t and ('shell',t,None)
        if not res: r=go('shift',lambda:shifts(lambda S:plain(f,n,on))); res=r and ('shift',r[0],dict(c=r[1]))
        if not res:
            put(f,FAM[f]); G.region=lambda V,kind,h,Ds,ci,sgn,asgs,bs,cov,T=None,j0=None: mean.best_region(V,kind,h,Ds,ci,sgn,asgs,bs,cov,T,j0); t=go('mean',lambda:plain(f,n,on)); res=t and ('shell',t,None)
    elif kind=='0':
        r=go('edge',lambda:edge(f,n,on,FAM[f])); res=r and ('edge',r[0],dict(pair=r[1]))
        if not res: r=go('edge shift',lambda:shifts(lambda S:edge(f,n,on,S))); res=r and ('edge shift',r[0],dict(c=r[1],pair=r[2]))
    else:
        global TERMS
        nm='num' if kind=='C' else 'paper two'; TERMS=60 if kind=='C' else 1500
        for k in VAR:
            variant(k); t=go('variant %d'%k,lambda:num(f,n))
            if t: res=(nm,t,dict(variant=k)); break
        if not res: r=go('num shift',lambda:shifts(lambda S:num(f,n))); res=r and (nm+' shift',r[0],dict(c=r[1]))
    o=dict(id=i,f=f,n=n,conv=conv,kind=kind,method=res[0] if res else 'none',data=res and res[2],B=res and Bof(res[1]),size=res and len(res[1]),note=note,seconds=round(time.time()-t0,1))
    if res: open(OUT+'%d.txt'%i,'w').write(res[1])
    json.dump(o,open(OUT+'%d.json'%i,'w')); return o
if __name__=='__main__':
    json.dump(dict(fam=FAM,new=new,fn=[(i,f,n,c) for i,f,n,c,_ in J]),open(OUT+'families.json','w')); J=sorted([j for j in J if not IDS or j[0] in IDS],key=lambda j:j[4])      # simple functions first
    from collections import Counter
    with mp.get_context('fork').Pool(NP,maxtasksperchild=1) as p:
        R=[]
        for o in p.imap_unordered(one,J): R.append(o); print(o['id'],o['kind'],o['conv'],o['method'],o['B'] and '%.1e'%o['B'],o['size'],o['data'],o['note'],o['seconds'],flush=True)
    print('RESULT functions',len(R),sorted(Counter((o['kind'],o['conv'],o['method']) for o in R).items()),'largest B %.1e'%max([o['B'] or 0 for o in R]),'cpu',round(sum(o['seconds'] for o in R)))
