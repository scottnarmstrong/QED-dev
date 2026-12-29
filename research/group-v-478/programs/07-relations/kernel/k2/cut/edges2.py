"""exsum.py : exact sum (integers, no residues) of all rows of table A over all sectors, orders -11 to 4, independent of the loader in Lean; comparison with target_A, close_A and the vanishing sectors.
A relation enters with the factor -1 of the library's relation: multiplier * (sum c e_a [shifted] - d [own])"""
import sys,os,collections,time,re
sys.path[:0]=['.','../vs']; from lib11 import *; import chg
T1=T0+'final3/'; SD=os.environ.get('SEC',K2+'vs/sec/'); G=base(); t0=time.time()
DEN=int(open(T1+'close_A.txt').readline().split()[1],16); W=720; LO=11; E=16; MOD=1<<(W*E)
Mp=chg.Maps(T0+'w/ball.map'); mk=chg.make(Mp,chg.hosts(K2+'leanw/Hosts17.lean'))
def lab(f,e): return f<<112|sum((x+8)<<(8*a) for a,x in enumerate(e))
R={}; D=collections.defaultdict(int); C={}; X={}
def rel(f,ij):
    if (f,ij) not in R:
        segs,cE,q=relation(G,f,ij); L=[]; i,j=divmod(ij,5)
        own=[(a,z) for l in segs for u in l if u[0]=='own' for a,z in u[2]]; img=[((1<<8*u[2]),u[1]-UP0-(1<<8*u[2]),u[2],u[3]) for l in segs for u in l if u[0]=='img']
        R[f,ij]=(own,img,q if i==j else 0,q)
    return R[f,ij]
OWN={}
def ownl(f,ij):
    if (f,ij) not in OWN: OWN[f,ij]=[u[2] for l in relation(G,f,ij)[0] for u in l if u[0]=='own']
    return OWN[f,ij]
def move(f1,s1,w,num):
    k=(f1,s1,w)
    if k not in C: c=mk(f1,s1,w); assert c['D']==1; C[k]=(c['k2'],dict(c['ls']),forms(c))
    f0,ls,fs=C[k]; key=k+(num,)
    if key not in X:
        v={0:1}
        for a in num:
            u=collections.defaultdict(int)
            for x,y in v.items():
                for k2,z in fs[a]: u[x+k2]+=y*z
            v=u
        # a form: key 0 is the constant, 256^m the variable m, which lowers the exponent m by 1
        X[key]=[(-x,y) for x,y in v.items() if y]
    return f0,ls,X[key]

# places.py : places of table A for each file, by kind; labels that stay in a file (closing rows) by residues modulo 2^61-1 at one value of e
P=2**61-1; ev=123456789123456789%P; ie=pow(ev,-1,P); pw={k:pow(ev,k,P) if k>=0 else pow(ie,-k,P) for k in range(-18,10)}
h=open(K2+'leanw/Hosts17.lean').read(); ZM=[[int(x) for x in re.findall(r'\((\d+),',h[h.index('def zeros%d :'%q):h.index('def zeros%d :'%q)+1200].split(']')[0])] for q in range(17)]
def van(L):
    f=L>>112; m=sum(1<<a for a in range(11) if (L>>(8*a)&255)>8); return any(z&m==m for z in ZM[f])

# edges.py OUTDIR PART OF : the rows of table A with their labels, one file for each sector: for each row u64: template, m, then m times (label, coefficient times multiplier modulo 2^61-1)
import array,zlib
OUT,PART,OF=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); os.makedirs(OUT,exist_ok=True); H=(1<<64)-59  # not 2^61-1: there 2^104 = 2^43, and two labels got one code
VC={}
def vz(L):
    if L not in VC: VC[L]=van(L)
    return VC[L]
hs=lambda L:((L%H)*0x9E3779B97F4A7C15%(1<<64))>>1<<1|(1 if vz(L) else 0)
tid=lambda x:hash(('t',)+x)&((1<<63)-1)

from itertools import islice
S1=T0+'set1/'; buf={}
def out(x):
    if x not in buf: buf[x]=array.array('Q')
    return buf[x]
CF=sys.argv[4]; cur=None; mine=False; n0=0
for l in open(CF):
    c0=l[0]
    if l.startswith('LAYER'): ev=(int(l.split()[5])-4)%P; assert int(l.split()[3])==P; continue
    if c0=='L' or l.startswith('REM'): continue
    if c0=='S': w=l.split(); cur=(int(w[1]),int(w[2])); hd=None; mine=zlib.crc32(b'%d_%d'%cur)%OF==PART; continue
    if c0=='M':
        w=l.split(); hd=(int(w[2]),int(w[3]),0); cur=hd[:2]; mine=zlib.crc32(b'%d_%d'%cur)%OF==PART; continue
    if c0=='T': continue
    assert c0 in 'RV',l
    if not mine: continue
    a=l.split(); v=int(a.pop())%P; D={}; F,S=cur
    if v==0: n0+=1; continue
    if c0=='V': e=tuple(map(int,a[1:])); mv=hd
    else:
        ij=int(a[1]); e=tuple(map(int,a[2:])); mv=(F,S,ij-99)
        if ij<100:
            own,img,cE,q=rel(F,ij); iq=pow(q,-1,P); v=v*iq%P; L=lab(F,e); w4=0; D[L]=((sum(z*e[a_] for a_,z in own)-4*cE)*v-cE*ev*(v-w4))%P
            for up,dn,a_,z in img:
                if e[a_]: D[L+up+dn]=(D.get(L+up+dn,0)+z*e[a_]*v)%P
            T=tid((F*20+ij,S))
    if c0=='V' or ij>=100:
        num=tuple(b_ for b_ in range(14) for _ in range(max(0,-e[b_]))); f0,ls,xs=move(*mv,num); e0=[0]*14
        for a_ in range(11):
            if e[a_]>0: e0[ls[a_]]=e[a_]
        L=lab(f0,e0); L1=lab(mv[0],e); D[L1]=(D.get(L1,0)-v)%P; T=tid((mv,num))
        for x_,y in xs: D[L+x_]=(D.get(L+x_,0)+y*v)%P
    D=[(L,z) for L,z in D.items() if z]; o=out('%d_%d'%cur); o.append(T); o.append(len(D))
    for L,z in D: o.append(hs(L)); o.append(z)
for x,o in buf.items(): open(OUT+'/'+x+'.e','wb').write(o.tobytes())
print('part',PART,'done',len(buf),'sectors, rows with multiplier 0:',n0,flush=True)

q=array.array('Q')
for L in VC: q.append(hs(L)); q.append(L&(1<<64)-1); q.append(L>>64)
open(OUT.rstrip('/')+'.lab%d'%PART,'wb').write(q.tobytes())
