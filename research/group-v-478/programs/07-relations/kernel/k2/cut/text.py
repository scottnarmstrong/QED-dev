"""text.py NAME OUT ROWS : the text of `row_table` (only the lines between the quotation marks) for a file of rows from split.py; environment WEL = "bits orders lowest", CUTS = file with the first labels of the closing tables and CLOSE = file with the labels of the closing rows of this file, both or none. From gen12.py"""
import sys,collections,os,math
sys.path[:0]=[((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/kernel/k2/gen'),((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/kernel/k2/vs')]
from lib11 import *; import chg
W,E,LO=map(int,os.environ['WEL'].split())
NAME,OUT,ROWS=sys.argv[1:4]; CUTS=os.environ.get('CUTS') or '-'; G=base(); fam=eval(open(K2+'gen/fam.txt').read())
def b64(z):
    s=''
    while z: s+=chr(48+(z&63)); z>>=6
    return s or '0'
def big(z):
    # like b64, but not quadratic
    n=(z.bit_length()+5)//6; by=z.to_bytes(3*((n+3)//4)+1,'little'); o=[]
    for i in range(0,3*((n+3)//4),3):
        x=by[i]|by[i+1]<<8|by[i+2]<<16; o+=[48+(x&63),48+(x>>6&63),48+(x>>12&63),48+(x>>18)]
    return bytes(o[:max(n,1)]).decode()
rel=collections.defaultdict(list); mov=collections.defaultdict(list); qs={}
SEC=[]
if 1:
    for l in open(ROWS):
        if l[0]=='S': F,S=map(int,l.split()[1:]); SEC.append('%d_%d'%(F,S)); hd=None; continue
        if l[0]=='M': _,f1,s1=l.split(); hd=(int(f1),int(s1),0); SEC.append('%s_%s'%(f1,s1)); continue
        a,b=l.split('|'); a=a.split(); b=b.split(); d,o,nu=int(b[0],16),int(b[1])+LO,[int(z,16) for z in b[2:]]; nu=nu[:E-o]
        while nu and nu[-1]==0: nu.pop()
        while nu and nu[0]==0: nu=nu[1:]; o+=1
        assert nu and o>=0,(x,l)
        if a[0]=='V': e=tuple(map(int,a[1:])); mp=hd
        else:
            ij=int(a[1]); e=tuple(map(int,a[2:]))
            if ij<100:
                r=F*20+ij
                if r not in qs: qs[r]=relation(G,F,ij)[2]
                d*=qs[r]; nu=[-z for z in nu]; g=math.gcd(d,*nu); rel[r,S].append((e,(o,d//g,[z//g for z in nu]))); continue   # the relations of the library have the opposite sign
            mp=(F,S,ij-99)
        g=math.gcd(d,*nu); mov[mp,tuple(b for b in range(14) for _ in range(max(0,-e[b])))].append((e,(o,d//g,[z//g for z in nu])))
Mp=chg.Maps(T0+'w/ball.map'); mk=chg.make(Mp,chg.hosts(K2+'leanw/Hosts17.lean')); maps=sorted({k[0] for k in mov}); mix={m:i for i,m in enumerate(maps)}
def rec(c,f,rl):
    k0=min(r[1][0] for r in c); D=math.lcm(*(r[1][1] for r in c)); y=[(o,[z*(D//d) for z in nu]) for _,(o,d,nu) in c]
    m=max(abs(z) for _,nu in y for z in nu); g=next(g for g in (32,16,11,8,7,6,5,4,3,2,1) if m<1<<(W//g-1))
    # the numerators with their own denominators, one width for each order; 0: the order is not there
    v=[[0]*(o-k0)+nu+[0]*(E-o-len(nu)) for _,(o,d,nu) in c]; w=[max(abs(z[k]) for z in v) for k in range(E-k0)]; w=[z and z.bit_length()+1 for z in w]; x=p=0
    for k in range(E-k0):
        if w[k]:
            for z in v: x|=(z[k]+(1<<(w[k]-1)))<<p; p+=w[k]
    pw=[[abs(x) if rl else x+6 for x in e] for e,_ in c]; assert all(0<=x<16 for e in pw for x in e)
    return f'{f} {len(c)} {k0} {g} {big(sum(x<<(4*a+56*r) for r,e in enumerate(pw) for a,x in enumerate(e)))} {",".join(map(str,w))} {",".join(big(d) for _,(o,d,nu) in c)} {big(x)}'
srt=lambda rr:sorted(rr,key=lambda r:(max(abs(z) for z in r[1][2]).bit_length()*(E-r[1][0]),r[1][0],r[1][1],r[0]))
EL=[0,32,128,288,352]
def pc(c):
    f,l1,gb,gr=prep(c,fam); ls=c['ls']; inl={a for a,_ in ls}; L=lambda l:' '.join([str(len(l))]+list(l)); row=lambda r:big(sum((z+128)<<e for z,e in zip(r,EL)))
    ix=lambda k:0 if k==0 else k.bit_length()//8+1; f=[[] if a in inl else l for a,l in enumerate(f)]; assert c['D']==1 and c['E']>0
    ec=['%d %d'%((128,128) if a in inl else (e+128,sum(z for i,z in l if i==1)+128)) for a,(e,l) in enumerate(c['gs'])]
    return ' '.join(['P',str(c['k']),str(c['k2']),str(fam.index(c['k'])),str(fam.index(c['k2'])),str(c['E']),L(map(row,c['X']) and [row(r) for r in c['X']]),L([row(r) for r in c['Y']]),L(['%d %d'%w for w in ls]),
        L([L([str(z+128) for z in r]) for r in c['C']]),L(ec),L([L(['%d %d'%(ix(k),z) for k,z in l]) for l in f]),big(l1),big(gb),L(['%s %d %d'%(big(m),max(s,0),max(-s,0)) for s,m in gr])])
o=[]; nr=[0,0]
if CUTS!='-':
    # J: first labels of the closing tables from the second on; S: number and sum of the labels of this file with a closing row, without those of vanishing sectors (a check). CUTS and CLOSE come from tables.cpp: host * 16^14 + sum of (power a + 6) * 16^a
    import array
    tl=lambda y:fam.index(y>>56)<<112|sum(((y>>(4*a)&15)+2)<<(8*a) for a in range(14))
    J=[int(l) for l in open(CUTS) if l.strip()]; assert J==sorted(J)
    if J: o.append(' '.join(['J']+[big(tl(l)) for l in J]))
    if os.environ.get('CLOSE'): c_=array.array('Q'); c_.frombytes(open(os.environ['CLOSE'],'rb').read()); o.append(f"S {len(c_)} {big(sum(map(tl,c_)))}")
o+=[pc(mk(*m)) for m in maps]
for (r,s),rr in sorted(rel.items()):
    rr=srt(rr); nr[0]+=len(rr); o+=[f'R {r} {s} '+rec(rr[a:a+32],fam.index(r//20),True) for a in range(0,len(rr),32)]
for (m,is_),rr in sorted(mov.items()):
    rr=srt(rr); nr[1]+=len(rr); o+=[f'M {mix[m]} {",".join(map(str,is_)) or "-"} '+rec(rr[a:a+32],fam.index(m[0]),False) for a in range(0,len(rr),32)]
hs=sorted({r//20 for r,_ in rel}); nrec=len(o)-len(maps)-(CUTS!='-'); P='QED.FourLoop.GroupV.'; R=P+'Relations.'
HD='/-\nCopyright (c) 2026 Scott Armstrong. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Scott Armstrong\n-/\nmodule\n\n'
open(OUT,'w').write('\n'.join(o)+'\n')
print(NAME,'sectors',len(set(SEC)),'relations',nr[0],'moves',nr[1],'records',nrec,'changes',len(maps),'hosts',hs,'bytes',os.path.getsize(OUT))
