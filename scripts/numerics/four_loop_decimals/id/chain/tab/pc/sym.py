"""Symbolic algebra for gent.py."""
import re,sys,random; from fractions import Fraction as Fr
K='@W@/id/link/kernel/crit_%s.lean'
CL=('001122','001212','001221','010122','010212','011022','012012','012021')
def table(w):
    t=open(K%w).read(); D={}
    lit=lambda s: eval(s.replace('⟨','(').replace('⟩',')').replace('\n',' '),{},{})
    for m in re.finditer(r'def (\w+) : List \([^\n]*\) :=\n(.*?)(?=\ndef )',t,re.S): D[m[1]]=lit(m[2].strip())
    join=lambda p:[x for i in range(len([k for k in D if re.fullmatch(p+r'_\d+',k)])) for x in D[f'{p}_{i}']]
    m=re.search(r'def data : Data := ⟨polys, ats, (\[[^\]]*\]), (\[.*\])⟩\n',t)
    return join('polys'),join('ats'),[(int(a),lit(ex),join('num'+i)) for a,ex,i in re.findall(r'⟨(\d+), (\[[^\]]*\]), num(\d+)⟩',m[2])]
TB={w:table(w) for w in CL}
def vals(w,x):
    """x: t1 t2 a0..a5 y -> per term (U, exponent, numerator at d=4)"""
    P,A,T=TB[w]
    def ev(p):
        r=0
        for m,c in p:
            v=Fr(c)
            for e,z in zip(m,x): v*=z**e
            r+=v
        return r
    pv=[ev(p) for p in P]; av=[ev(N)/pv[b] for N,b in A]; out=[]
    for u,ex,num in T:
        n=0
        for cf,m in num:
            v=Fr(sum(c*4**i for i,c in enumerate(cf)))
            for a,k in m: v*=av[a]**k
            n+=v
        out.append((pv[u],sum(pv[a]/pv[b] for a,b in ex),n))
    return out
def moves(w):
    """(word, line map p, photon swap): line j of the new word is line p[j] of w"""
    k=w.index('0',1)
    for sw in (0,1):
        for ro in (0,1):
            for rv in (0,1):
                v=w; p=list(range(6))
                if sw: v=v.translate(str.maketrans('12','21'))
                if ro: v=v[k:]+v[:k]; p=p[k:]+p[:k]
                if rv: v=v[0]+v[:0:-1]; p=p[::-1]
                yield v,p,sw,(sw,ro,rv)
if __name__=='__main__':
    random.seed(1); allw=set()
    for w in CL:
        t=[Fr(random.randint(1,40),random.randint(1,40)) for _ in range(2)]; a=[Fr(random.randint(1,40),random.randint(1,40)) for _ in range(6)]; y=Fr(3,7); o=vals(w,t+a+[y])
        for v,p,sw,g in moves(w):
            allw.add(v)
            if v==w:
                n=vals(w,(t[::-1] if sw else t)+[a[j] for j in p]+[y])
                print(w,g,'word equal',n[0]==o[0],'subtractions equal as a set',sorted(n[1:])==sorted(o[1:]),'sum of terms',len(o)-1)
    print('words reached',len(allw))
