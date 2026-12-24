"""Soft letters of j2 (F1 of f2a, f2b), derived from the exact kind-t label tables, mod p at d = argv[1]. Exports 2b letters as {(mode,'-'): poly8} and 2a label tables.
modes: K = delta kept in b, on-shell exponent; F = on-shell; S = exp(-a1). poly key (w1,x1,0,0,D0^i,D3^j,delta1,0)."""
import sys,os
_j=sys.argv[1]; _k=sys.argv[:]; sys.argv=['x',_j,'1','all']; exec(open('hs.py').read().split("# identity M + c G")[0])
src=open('hs.py').read(); 
def grab(a,b): i=src.index(a); return src[i:src.index(b,i)]
exec(grab("def Mrow(p)","if INS=='true': assert")); exec(grab("def TA(o,oI)","TB=lambda")); exec(grab("def red(p)","def TC(o)")); cw=lambda k:2*k[4]+k[5]; exec(grab("def Cface(p,ds,J=2)","def red(p)"))
sys.argv=_k
ev=lambda cc:sum(z*pow(DD,i,PP) for i,z in enumerate(cc))%PP
GV,GM=geom9({0:([1,0,0,0],0),1:([0,1,0,0],0),3:([1,0,0,1],1),4:([1,1,0,1],1)},(0,1)); GV1,GM1=geom9({0:([1,0,0,0],0),3:([1,0,0,1],1)},(0,))
def poly(N,V,m2,line):          # label table (Minkowski, sign (-1)^sum) -> outer polynomial at parent (1,1,3,2) or (1,3)
    nu=[1,int(line),0,3,2*int(line),0,0,0,0]; T=[]
    for l,cc in N:
        a=[nu[i]-l[i] for i in range(9)]; assert min(a)>=0,(l,nu); v=ev(cc)*(-1)**(sum(l)%2)%PP
        if v: T.append((tuple(a),v))
    us={i for t,_ in T for i in range(9) if t[i]}; assert all(V[i][2]==0 for i in us); memo.clear()
    return e8(inner([[v[0],v[1],0,-v[3]] if i in us else [0]*4 for i,v in enumerate(V)],m2,T,PP))
NB=numer('t',tokens('2b'),GV,GM); insT,grT=contract(tokens('2b'),(1,4)); Xb=poly(NB,GV,GM,1); Ib=lin((poly(numer('t',insT,GV1,GM1),GV1,GM1,0),2)); Gb=poly(numer('t',grT,GV1,GM1),GV1,GM1,0)
cG=(d_-2)*(d_-2)/(2*(d_-1)); fw=e8(pa(W1,mono(fc,w1=1,x1=1))); rho=e8(rhod); osd=lin((fw,1),(rho,1)); lead=lambda p:{k:v for k,v in p.items() if k[0]==1}
idA=lin((Mrow(Xb),1),(Gb,cG),(Ib,-1))=={}
_ji=os.environ.get('INSC','true')      # INSC: insertion coefficient used in the soft letter C as well (control)
if _ji!='true': Ib=lin((Ib,1),(Gb,{'half':h-cG,'zero':-cG}[_ji]))
O1=lambda p,m='K':{(m,'-'):p}
def TC1(o,J=1): return {m:q for m,q in ((m,q) for m,q in _tc(o,J).items()) if q}
def _tc(o,J):
    r={}
    for m,p in o.items(): r=oadd((r,1),({tuple('F' if q=='K' else q for q in m):red(Cface(p,[0] if m[0]=='K' else [],J))},1))
    return r
BX=O1(Xb); BA=TA(BX,O1(Ib)); UVb=oadd((BX,1),(BA,-1)); C_X,C_A=TC1(BX),TC1(BA); C_b=oadd((C_X,1),(C_A,-1))
lab=lambda l,c:(l,(c,))
D22=poly([lab((1,1,0,2,2,0,0,0,0),128)],GV,GM,1); D31=poly([lab((1,1,0,3,1,0,0,0,0),256)],GV,GM,1); J11=lin((poly([lab((1,1,0,3,1,0,0,0,0),256)],GV,GM,1),1)); J11={k:v for k,v in J11.items() if k[4:6]==(0,0)}   # D4 on shell: outer label (1,3), D3^0
D_0=oadd((O1(D22),1),(O1(D31),1)); D_row=O1(J11,'F'); D_b=oadd((D_0,1),(D_row,-1)); DC_b=TC1(D_b); DC_0,DC_row=TC1(D_0),TC1(D_row)
# product nested term: coefficient of both soft, lifted plainly: 128 J12 J12 - 256 J12 J12
DCprod={('F','-'):{(0,0,0,0,0,1,0,0):Q(128-256)}}
if __name__=='__main__':
    print('d',DD); print('2b: row identity M + c G = 2I:',idA)
    sh=lambda o:{m:{k:v for k,v in p.items()} for m,p in o.items()}
    print('2b one-soft C = T_C(1-T_A)X by soft weight:',{(m[0],w):len([k for k in p if cw(k)==w]) for m,p in C_b.items() for w in (0,1)},'outer keys',{k[4:6] for p in C_b.values() for k in p})
    print('   (without T_A: weight 0 terms',{m[0]:len([k for k in p if cw(k)==0]) for m,p in C_X.items()},')'); print('   C inner:',sh(C_b))
    print('2b D letter: 128 J22 -> ',D22,' 256 J31 ->',D31); print('   nested T_C(D):',sh(DC_b))
    # D face of the bare graph: weights w:2 x:1 D0:2 D3:1 ; compare leading part of (1-T_A)X (on-shell classes) with that of D
    dw=lambda k:2*k[0]+k[1]+cw(k)-k[6]; 
    for nm,o in (('X',UVb),('D',D_b)):
        for m,p in o.items():
            if m[0]=='S': continue
            mn=min(dw(k) for k in p); print('   ',nm,m[0],'min weight',mn,{k:v for k,v in p.items() if dw(k)==mn})
