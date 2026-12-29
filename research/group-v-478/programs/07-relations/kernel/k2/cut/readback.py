"""readback.py CERTIFICATE EXACT FILE.bin TEXT... : check of the texts of the files against the list. TEXT is <number>.txt with the lines P, R, M (text.py) or a Lean file <number>=PATH that contains them. Environment WEL as for text.py.
Every row is unpacked again and brought to one normal form: relation (host, sector, i j) or change of momenta, powers, and the multiplier as reduced exact numbers for each order below 5. For each file the rows of the list (read directly, without split.py) and the rows of the text must agree: for each group (relation and sector; change of momenta) the number of rows and the sum of 128-bit hashes. For changes of momenta the text has numbers in place of the names of the list, so there the groups are compared as a set.
Not compared: the matrices in the lines P and the relations themselves; those the kernel tests"""
import sys,array,os,math,binascii,collections
from hashlib import blake2b
K2=((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/kernel/k2/'); os.chdir(K2+'gen') if os.environ.get('CD') else None
W,E,LO=map(int,os.environ['WEL'].split()); TOP=E-LO
A=bytes(range(48,112)); B64=b'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/'; TR=bytes.maketrans(A,B64)
def num(s):
    s=s.encode()[::-1]; s=b'0'*(-len(s)%4)+s; return int.from_bytes(binascii.a2b_base64(s.translate(TR)),'big')
def norm(k0,d,nu):
    nu=nu[:max(0,TOP-k0)]
    while nu and nu[-1]==0: nu.pop()
    while nu and nu[0]==0: nu=nu[1:]; k0+=1
    assert nu and d>0; g=math.gcd(d,*nu); return '%d %x %s'%(k0,d//g,' '.join('%x'%(z//g) for z in nu))
def h(e,s): return int.from_bytes(blake2b((' '.join(map(str,e))+'|'+s).encode(),digest_size=16).digest(),'big')
def text(p,q):
    """groups of the text: relations {(host, ij, sector): [rows, sum]}, changes {number: [host of the change, rows, sum]}"""
    R=collections.defaultdict(lambda:[0,0]); M=collections.defaultdict(lambda:[0,0]); PM=[]; FM={}
    for l in open(p):
        w=l.rstrip('\n').split(' ')
        if len(w)<11 or w[0] not in ('P','R','M'): continue
        if w[0]=='P': PM.append((int(w[1]),int(w[2]))); continue
        rl=w[0]=='R'; f,n,k0,g,u,wd,ds,xs=w[3:11]; n=int(n); k0=int(k0); u=num(u); x=num(xs); wd=list(map(int,wd.split(','))); ds=[num(d) for d in ds.split(',')]; assert len(ds)==n and 1<=n<=32
        cols=[]
        for b in wd:
            m=(1<<b)-1; cols.append([(x>>(b*i)&m)-(1<<(b-1)) for i in range(n)] if b else [0]*n); x>>=b*n
        assert x==0
        for i in range(n):
            e=[u>>(56*i+4*a)&15 for a in range(14)]; nu=[c[i] for c in cols]
            if rl: r=int(w[1]); F,ij=divmod(r,20); s=int(w[2]); e=[x if s>>a&1 else -x for a,x in enumerate(e)]; nu=[-z*q(F,ij) for z in nu]; G=R[F,ij,s]
            else:
                e=[x-6 for x in e]; G=M[int(w[1])]; FM[int(w[1])]=PM[int(w[1])]; neg=','.join(str(a) for a in range(14) for _ in range(max(0,-e[a]))) or '-'; assert neg==w[2],(neg,w[:3])
            G[0]+=1; G[1]+=h(e,norm(k0-LO,ds[i],nu))
        assert u>>(56*n)==0
    return dict(R),sorted((FM[m][0],c,s) for m,(c,s) in M.items())
if __name__=='__main__':
    C,X,B=sys.argv[1:4]; T={}
    for a in sys.argv[4:]:
        if '=' in a: k,v=a.split('=',1)
        else: k,v=os.path.basename(a).split('.')[0],a
        T[int(k)]=v
    b=array.array('I'); b.frombytes(open(B,'rb').read())
    sys.path.insert(0,K2+'gen'); sys.path.insert(0,K2+'vs'); from lib11 import base,relation; G0=base(); qs={}
    def q(F,ij):
        if (F,ij) not in qs: qs[F,ij]=relation(G0,F,ij)[2]
        return qs[F,ij]
    LR={n:collections.defaultdict(lambda:[0,0]) for n in T}; LM={n:collections.defaultdict(lambda:[0,0]) for n in T}; i=0; ex=open(X)
    for l in open(C):
        c=l[0]
        if c=='S': w=l.split(); F,S=int(w[1]),int(w[2])
        elif c=='M': w=l.split(); hd=(int(w[2]),int(w[3]),0)
        elif c=='V' or (c=='R' and not l.startswith('REM')):
            t=ex.readline(); n=b[i]; i+=1
            if n not in T: continue
            w=l.split(); t=t.split(); s=norm(int(t[3]),int(t[2],16),[int(z,16) for z in t[4:]])
            if c=='V': k=hd; e=w[1:15]; Z=LM[n][k]
            elif int(w[1])>=100: k=(F,S,int(w[1])-99); e=w[2:16]; Z=LM[n][k]
            else: k=(F,int(w[1]),S); e=w[2:16]; Z=LR[n][k]
            Z[0]+=1; Z[1]+=h(list(map(int,e)),s)
    assert i==len(b); bad=0
    for n in T:
        R,M=text(T[n],q); m=sorted((k[0],c,s) for k,(c,s) in LM[n].items()); r=dict(LR[n]); ok=r==R and m==M; bad+=not ok
        print(n,'relations',sum(c for c,_ in R.values()),'in',len(R),'groups, moves',sum(x[1] for x in M),'in',len(M),'groups:','agrees with the list' if ok else 'DIFFERS: relations %d groups, moves %d groups'%(sum(r.get(k)!=R.get(k) for k in set(r)|set(R)),len(set(m)^set(M))),flush=True)
    sys.exit(bad>0)
