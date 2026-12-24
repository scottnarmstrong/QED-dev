"""F1 side (kind t), two loops, both photons soft. Run inside a copy of the laptop's folder sharp/. usage: f1_uvsoft.py d_int
f2a: raw leading coefficient of {D}, {D,vertex block}, {D,C,vertex block} (None = vanishes). f2b: UV row of the inner self-energy A=(1,4)
(sharp leading part, and the insertion rows), D-truncated against D- and C-truncated (C = outer photon), as polynomials in w1,x1,D0,D3 at that d."""
import sys,os; sys.path.insert(0,'.'); dd=int(sys.argv[1]); os.environ['DIMD']=str(dd); sys.argv=['x']
import sh; from sh import *
from fractions import Fraction as Fr
V,m2=geo('2a'); N=numer('t',tokens('2a'),V,m2); f=lift('2a',N,V,m2,nuof(N)); print('d',dd,'f2a parent',f.nu,'tadpole',f.tads)
A,B=UVel(f,(1,4,5)),UVel(f,(0,3,4)); D=IRel(f,(0,1),(3,4,5)); C0,C1=IRel(f,(0,),(3,)),IRel(f,(1,),(5,))
for n,t in (('D',(D,)),('D C0',(D,C0)),('D C1',(D,C1)),('D A',(D,A)),('D B',(D,B)),('D C0 A',(D,C0,A)),('D C1 A',(D,C1,A)),('D C0 B',(D,C0,B)),('D C1 B',(D,C1,B))):
    r=[]
    for seed in (1,2,3):
        q,al,_=forest.raw(f,t,[0]*9,seed,2,(1,)*9); r.append(None if q is None else (q[0],q[1][0]!=0))
    print('  f2a {%s}'%n,r)
import subprocess
code='''
import sys; sys.path.insert(0,'.'); sys.argv=%s
from twoloop import *
tk=tokens('2b'); N=numer('t',tk,V2,m2_); n=nu(N); c=table('2b','t',tk,n,V2,m2_,True); insT,grT=contract(tk,(1,4)); n3,n4=n[3],n[4]
assert not any(k[2] or k[3] for k in c)
I=table('','t',insT,[1,0,0,n3]+[0]*5,V1,m1_,False)
wC=lambda k:2-n3+2*k[4]+k[5]; wD=lambda k:4-n3-n4+2*k[0]+k[1]+2*k[4]+k[5]
lead={k:v for k,v in c.items() if k[0]==1 and v}
fcx=(d*d-4)/4; os_={(1,0):1,(1,1):fcx,(0,1):2,(0,2):(d-2)-1,(0,3):-(d-2)/2}
rows={'sharp leading part':lead,'insertion rows':{(a,b,0,0,i,j):x*y for (i,j),x in I.items() if x for (a,b),y in os_.items()}}
print('  f2b parent nu3,nu4',n3,n4,'max w1',max(k[0] for k in c))
for nm,r in rows.items():
    TD={k:v for k,v in r.items() if wD(k)<=0}; TDC={k:v for k,v in r.items() if wC(k)<=0 and wD(k)<=0}
    print('  f2b',nm,'terms',len(r),'| T_D',{k:str(v) for k,v in TD.items()} if len(TD)<6 else len(TD),'| T_D - T_D T_C =',{k:v for k,v in TD.items() if k not in TDC} or 0,'| block order min',min(4-2-n4+2*k[0]+k[1] for k in r))
'''%(['x','md','0.01','1000'] if dd==4 else ['x','dr',str(Fr(4-dd,2))])
q=subprocess.run([sys.executable,'-c',code],capture_output=True,text=True,env=os.environ); print('\n'.join(l for l in q.stdout.split('\n') if l.startswith('  f2b')) or q.stderr[-500:])
