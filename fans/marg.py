"""marg.py FAMILY d MODE [i/n] ; MODE = scan (all rays of (F)), list (compare with the old scan lists, bounds 2 and 3), ctrl (letters removed). Uses the published scan code unchanged (exec of its definitions)."""
import os,sys,json,time
from math import gcd
fam,dim,mode=sys.argv[1],sys.argv[2],sys.argv[3]; chk=sys.argv[4] if len(sys.argv)>4 else '0/1'; ROOT=os.path.dirname(os.path.abspath(__file__)); RF=os.environ.get('RAYFILE',f'{ROOT}/rays/{fam}.txt')
os.environ['DIMD']=dim; os.environ.setdefault('SK','30' if fam=='h' else '16'); os.chdir(ROOT+'/work'); sys.path.insert(0,'.'); FR=[tuple(map(int,l.split())) for l in open(RF)]; _so=sys.stdout; sys.stdout=open(os.devnull,'w'); LETT=None
if fam=='h':
    sys.argv=['hscan.py',dim,'2','ctrl' if mode=='ctrl' else 'all','0/1']; SRC_=open('hscan.py').read(); exec(SRC_[:SRC_.index("t0=time.time(); rs=enumrays")])
    import random
    for l_ in SRC_.split('\n'):
        if l_.startswith('rg=') or l_.startswith('ev='): exec(l_)
    MRG=lambda w,md='all':[(q[0],q[1]) for q in ev(md,tuple(w))[0]]; LETT=[('no'+c,'no'+c) for c in 'ABCDE']; ORD=lambda sp,w:os_(sp,w); L9=lambda w:w; SPEC=specs; BARE='bare'
    def oldlist(cap):
        r={(1,)*6}
        for w in enumrays(BASEP,n,cap):
            for sp in specs: o=os_(sp,w); r.add(tuple(x-o for x in w[:6]))
        return r
    BASEP=base; 
elif fam.startswith('j2'):
    sys.argv=['scan_j2.py',fam[2:],'2','0/1']; s=open('scan_j2.py').read(); exec(s[:s.index("t0=time.time(); ps,specs=polys(fo)")]); al_=[t[0] for t in TERMS]
    MRG=lambda w,drop=():[(q[0],q[1]) for q in margin(full(f.L,w),drop=drop)]; BARE=al_[1:]; LETT=[(c,[t for t in al_ if c in t]) for c in sorted({c for t in al_ for c in t if c!='1'})]+[('term '+t,[t]) for t in al_]
else:
    if fam.startswith('y2'):
        os.environ['KIND']='S'; sys.argv=['scan2.py',fam[2:],'2','0/1']; s=open('scan2.py').read(); exec(s[:s.index("t0=time.time(); ps,specs=polys(fo)")])
        f.L=[l for l in f.L if l!=2]; n=len(f.L); ix={l:i for i,l in enumerate(f.L)}; _raw=forest.raw
        def raw_(F_,*a):
            if 2 in F_.L: return _raw(F_,*a)
            q=F_.L; F_.L=sorted(q+[2])
            try: return _raw(F_,*a)
            finally: F_.L=q
        forest.raw=raw_
    else: sys.argv=['scan.py',fam,'2','0/1']; s=open('scan.py').read(); exec(s[:s.index("t0=time.time(); ps,specs=polys(fo)")])
    MRG=lambda w,sel=None:[(q[0],q[1]) for q in value(fo if sel is None else sel,full(f.L,w))[0]]; BARE=[()]; LETT=[(c,[t for t,q in zip(fo,names) if c not in q]) for c in sorted({c for t in names for c in t if c!='1'})]+[('term '+q,[t for t,q2 in zip(fo,names) if q2!=q]) for q in names]
if fam!='h':
    def oldlist(cap):
        ps,sp=polys(fo); r={(1,)*n}
        for w in enumrays(ps,n,cap):
            w9=full(f.L,w)
            for z in sp: o=ordspec(z,w9); r.add(tuple(x-o for x in w))
        return r
sys.stdout=_so; mn=lambda r:min([q[0] for q in r]+[99])
def prim(w):
    g=0
    for x in w: g=gcd(g,x)
    return tuple(x//g for x in w) if g else tuple(w)
t0=time.time()
if mode=='list':
    out={}
    for cap in (2,3): o={prim(w) for w in oldlist(cap)}; o.discard((0,)*len(FR[0])); m=[w for w in FR if w not in o]; out[cap]=m; print(fam,'rays of (F)',len(FR),'old list bound',cap,':',len(o),'vectors; missing from it',len(m),m[:6],round(time.time()-t0),'s',flush=True)
    json.dump({str(k):v for k,v in out.items()},open(f'{ROOT}/rays/missing_{fam}.json','w'))
elif mode=='scan':
    i,k=map(int,chk.split('/')); h={}; bad=[]; per={}
    for w in FR[i::k]:
        r=MRG(w); b=min(mn(r),99); h[b]=h.get(b,0)+1; per[str(w)]=b
        if b<=0: bad.append((w,r))
    json.dump(per,open(f'{ROOT}/log/m_{fam}_{dim}_{i}.json','w')); print(fam,'d',dim,'chunk',chk,'DONE',len(FR[i::k]),'min margin',min(h),'hist',dict(sorted(h.items())),'nonpositive',len(bad),bad[:4],round(time.time()-t0),'s',flush=True)
else:
    B=[w for w in FR if mn(MRG(w,BARE))<=0]; TST=FR if len(FR)<=100 else B; print(fam,'d',dim,'bare nonpositive on',len(B),'of',len(FR),flush=True)
    for lab,sel in LETT:
        bad=[(w,m) for w in TST for m in [mn(MRG(w,sel))] if m<=0]; print(fam,'d',dim,'without',lab,'nonpositive',len(bad),bad[:2],'FAILS' if bad else 'PASSES',round(time.time()-t0),'s',flush=True)
