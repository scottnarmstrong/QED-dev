"""hidrows.py split | merge: the six relations between sectors as polynomials in h and M. split: w/hid.d -> w/hs.d, rows 10*k+j (k = 1..6): j=0 constant part, 1 factor of M, 2 factor of h. merge: w/hs.poly, w/hs.lab, w/hs.rows -> rows 900001..900006 of w/P.poly replaced (new file w/P2.poly)"""
import sys,collections
P=2**61-1; d=137814509545314243; h=(d-4)*pow(2,-1,P)%P
def rat(x,B=2**29):
    r0,r1,t0,t1=P,x%P,0,1
    while r1>B: q=r0//r1; r0,r1,t0,t1=r1,r0-q*r1,t1,t0-q*t1
    return (r1,t1) if t1>0 else (-r1,-t1)
if sys.argv[1]=='split':
    k={}; out=collections.defaultdict(list)
    for l in open('w/hid.d'):
        t=l.split(); k.setdefault(t[0],len(k)+1); x=int(t[-1]); r=rat(x)
        if r[1]==1 and abs(r[0])<50: co={0:r[0]}
        elif r[1]==71:
            s=[(a,b) for b in range(-9,10) for a in range(-9,10) if 71*a+83*b==r[0]]; assert len(s)==1,s; co={0:s[0][0],1:s[0][1]}
        else:
            s=[(a,b) for b in range(-9,10) for a in range(-9,10) if (a+b*h-x)%P==0]; assert len(s)==1,s; co={0:s[0][0],2:s[0][1]}
        if len(co)>1: print('relation',k[t[0]],'coefficient',r,'->',' + '.join('%d%s'%(c,('','*M','*h')[j]) for j,c in co.items()))
        for j,c in co.items():
            if c: out[900000+10*k[t[0]]+j].append(' '.join([str(900000+10*k[t[0]]+j)]+t[1:-1]+[str(c%P)]))
    open('w/hs.d','w').write('\n'.join('\n'.join(v) for i,v in sorted(out.items()))+'\n'); print('rows',sorted(out))
else:
    key={}; 
    for l in open('w/P.lab'): a=l.split(None,1); key[a[1].strip()]=int(a[0])
    lab={int(l.split(None,1)[0]):l.split(None,1)[1].strip() for l in open('w/hs.lab')}; f=open('w/hs.poly'); nl,ne,nr=map(int,f.readline().split()); L=[l for l in f]; ids=[int(x) for x in open('w/hs.rows')]; assert len(ids)==nr
    new=collections.defaultdict(lambda: collections.defaultdict(lambda: collections.defaultdict(int)))
    from fractions import Fraction as Q
    for i,l in zip(ids,L[ne:]):
        t=l.split(); p=1; k,j=divmod(i-900000,10)
        for _ in range(int(t[0])):
            m,q=int(t[p]),int(t[p+1]); p+=2; assert q>0
            for _ in range(q): a,b,x,y=map(int,t[p:p+4]); p+=4; new[k][key[lab[m]]][a+(j==2),b+(j==1)]+=Q(x,y)
    rows=[int(x) for x in open('w/P.rows')]; g=open('w/P.poly'); o=open('w/P2.poly','w'); hd=g.readline(); o.write(hd); nl,ne,nr=map(int,hd.split())
    for _ in range(ne): o.write(g.readline())
    for i in rows:
        l=g.readline()
        if i>900000 and i<900007:
            r=[(m,{e:c for e,c in v.items() if c}) for m,v in sorted(new[i-900000].items())]; r=[(m,v) for m,v in r if v]; l=str(len(r))+''.join(' %d %d'%(m,len(v))+''.join(' %d %d %d %d'%(e[0],e[1],c.numerator,c.denominator) for e,c in sorted(v.items())) for m,v in r)+'\n'; print(i,'entries',len(r),'degree in h, M',max(e[0] for m,v in r for e in v),max(e[1] for m,v in r for e in v))
        o.write(l)
    assert not g.readline(); o.close()
