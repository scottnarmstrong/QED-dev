"""pointwise majorant test. args: seed n range(log10)"""
import sys,random,time; from dens import *
mp.mp.dps=int(sys.argv[4]) if len(sys.argv)>4 else 60
seed,n,L=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); rg=random.Random(seed); t0=time.time(); w=dict(a=(0,None),b=(0,None),jF=(0,None),all=(0,None)); ctl={}; bad=0
Dl=None
for i in range(n):
    if i%50==0:
        th=rg.uniform(0,2*mp.pi); d=mp.mpf(4) if i%200==0 else 4+mp.mpf(rg.uniform(0,.2))*mp.expjpi(rg.uniform(0,2)); Dl=Dens(d)
    if i%2: x=[rg.uniform(-L,L) for _ in range(5)]
    else:   # along a random ray of the two fans' type with noise: soft/UV/mixed scaling
        t=rg.uniform(0,L); v=rg.choice([(1,0,.5,0,0),(0,1,0,.5,.5),(1,1,.5,.5,.5),(-1,1,-1,.5,.5),(1,-1,.5,-1,-1),(0,-1,0,-1,-1),(-1,0,-1,-1,0),(-1,-1,-1,-1,-1),(1,2,.5,1,1),(2,1,1,.5,.5),(1,-1,.5,-1,0),(-1,1,-1,-1,.5)]); x=[t*q+rg.gauss(0,.4) for q in v]
    al=[mp.mpf(10)**q for q in x]; a0,a1,e3,e4,e5=al
    P=dict(a=(Dl.ga(*al),Dl.Ma(*al)),b=(Dl.gb(a1,a0,e3,e4),Dl.Mb(a1,a0,e3,e4)),jF=(Dl.jF(a1,a0,e3,e4),Dl.MjF(a1,a0,e3,e4)))
    ph=1/(1+e5)**2; P['all']=(P['a'][0]+ph*(P['b'][0]-P['jF'][0]),P['a'][1]+ph*(P['b'][1]+P['jF'][1]))
    for k,(g,m) in P.items():
        q=abs(g)/m if m>0 else (mp.inf if g else mp.mpf(0))
        if q>w[k][0]: w[k]=(q,[round(z,2) for z in x])
        if q>1: bad+=1
    # controls: drop A in f2a ; drop D-DA in f2b ; drop A in f2b
    Xa,Aa,Ba=Dl.ga(*al,forests=True); Xb,Ab,Db,DAb=Dl.gb(a1,a0,e3,e4,forests=True)
    for nm,g,m in (('f2a without T_A',Xa-Ba,P['a'][1]),('f2b without T_A',Xb-Db,P['b'][1]),('f2b without T_D',Xb-Ab,P['b'][1])):
        q=abs(g)/m; 
        if q>ctl.get(nm,(0,0))[0]: ctl[nm]=(q,[round(z,2) for z in x]); 
        if q>1: ctl[nm+' #viol']=ctl.get(nm+' #viol',0)+1
print('seed',seed,'n',n,'range 10^+-',L,'violations',bad,{k:(mp.nstr(v[0],5),v[1]) for k,v in w.items()}); print('  controls',{k:((mp.nstr(v[0],4),v[1]) if isinstance(v,tuple) else v) for k,v in ctl.items()},round(time.time()-t0),'s')
