"""Values of the words with one photon and one mass insertion (E_WORD.json)."""
import sys,json,math
from fractions import Fraction as Fr
from collections import defaultdict
P='@W@/id/dec/'; sys.path.insert(0,P+'inner')
WORDS=['00113','00131','00311','01013','01031','01103','01130','01301','01310','03011','03101','03110']
L=2; Q=2; DS=[(0,0),(0,1),(1,1),(0,2),(1,2)]; DR=DS[:3]
VACALL=[[0,[1,0,0]],[1,[0,1,0]],[1,[1,-1,0]]]
sg=lambda v:list(v) if next(c for c in v if c)>0 else [-c for c in v]
dot=lambda a,b:(min(a,b),max(a,b))
def vectors(w):
    """momenta of the five electron lines (before, between and after the letters), then of the photon"""
    ph=0; ext=-1; o=[]
    for c in w[1:]+'.':
        o.append([ph,1,ext])
        if c=='0': ext=0
        if c=='1': ph=-1 if ph==0 else 0
    return o+[[1,0,0]]
def pair(v,w):
    o=defaultdict(Fr)
    for a in range(3):
        for b in range(3):
            if v[a]*w[b]: o[dot(a,b)]+=v[a]*w[b]
    return {k:c for k,c in o.items() if c}
clean=lambda R:{k:v for k,v in ((k,{a:x for a,x in v.items() if x}) for k,v in R.items()) if v}
def build(w,trace):
    vec=vectors(w); mass=[1]*5+[0]; LN=sorted({(m,tuple(sg(v))) for m,v in zip(mass,vec)}); LN=[[m,list(v)] for m,v in LN]
    idx=[LN.index([m,sg(v)]) for m,v in zip(mass,vec)]; n=len(LN); DEN=[idx.count(i) for i in range(n)]
    H=defaultdict(lambda:defaultdict(Fr))
    for c,PP in trace:
        po={((),0):Fr(1)}
        for i,j in PP:
            r=defaultdict(Fr)
            for (m,k),x in po.items():
                for g,y in pair(vec[i],vec[j]).items(): r[(m,k+1) if g==(Q,Q) else (tuple(sorted(m+(g,))),k)]+=x*y
            po=r
        for key,x in po.items():
            for a,q in enumerate(c): H[key][a]+=x*q
    H=clean(H); lv=[l[1] for l in LN]; z0=(0,)*n
    x=lambda *I:tuple(I.count(i) for i in range(n)); kl=lambda i:[(a,lv[i][a]) for a in range(L) if lv[i][a]]
    def rest1(m):
        ext=[g[0] for g in m if g[1]==Q]; M=tuple(g for g in m if g[1]!=Q); o=[]
        if not ext:
            for i in range(n):
                if lv[i][Q]: o.append((0,x(i),M,Fr(-lv[i][Q]**2)))
                for j in range(n):
                    if lv[i][Q]*lv[j][Q]: o+=[(1,x(i,j),tuple(sorted(M+(dot(a,b),))),Fr(4*lv[i][Q]*lv[j][Q]*u*v)) for a,u in kl(i) for b,v in kl(j)]
        elif len(ext)==1:
            for i in range(n):
                if lv[i][Q]: o+=[(1,x(i),tuple(sorted(M+(dot(ext[0],a),))),Fr(-4*lv[i][Q]*u)) for a,u in kl(i)]
        elif len(ext)==2: o.append((1,z0,tuple(sorted(M+(dot(*ext),))),Fr(2)))
        return o
    R0,R1=(defaultdict(lambda:defaultdict(Fr)) for _ in 'ab')
    for (m,k),c in H.items():
        free=all(g[1]!=Q for g in m)
        for a,y in c.items():
            if k==0 and free: R0[z0,m][a]+=y
            if k==1 and free: R1[z0,m][a+1]+=2*y
            if k==0:
                for lap,r,mm,u in rest1(m): R1[r,mm][a+1-lap]+=y*u*(1 if lap else 2)
    R0,R1=clean(R0),clean(R1)
    VAC=[v for v in VACALL if v in [[m,sg(u[:2]+[0])] for m,u in LN]]; F=[VAC.index([m,sg(u[:2]+[0])]) for m,u in LN]
    cnt=lambda m,D:[m.count(g) for g in D]
    def lab(Z):
        o=defaultdict(lambda:defaultdict(Fr))
        for (r,m),c in Z.items():
            f=math.prod(Fr(math.factorial(DEN[i]-1+r[i]),math.factorial(DEN[i]-1)) for i in range(n))
            den=tuple(sum(DEN[i]+r[i] for i in range(n) if F[i]==j) for j in range(len(VAC)))
            for a,y in c.items(): o[den,m][a]+=y*f
        return clean(o)
    g=defaultdict(dict)
    for (m,k),c in H.items():
        for a,y in c.items(): g[m][a,k]=y
    allint=[y for R in (H,R0,R1,lab(R0),lab(R1)) for c in R.values() for y in c.values()]; assert all(y.denominator==1 for y in allint)
    ro=lambda Z,dn:[['rest',list(k[0]),cnt(k[1],DR),[[a,int(y)] for a,y in sorted(c.items())],dn] for k,c in sorted(lab(Z).items())]
    J=dict(about="s*tableInt 6 (term 0) = H(s) - H(0) - s H'(0), before the division by loopGamma^2; coefficients of H at s: [power of d, power of s, c], at rest: [power of d, c]; last entry [a,b]: denominator b*d^a, that is 1 or 2d; dots p_a.p_b without factor 2, momenta p0 photon, p1 electron, 2 = external",
      word=w,loops=2,parameters=idx[5:]+idx[:5],join=F,sector_s=dict(lines=LN,dots=DS),sector_rest=dict(lines=VAC,dots=DR),
      Hs=[['s',DEN,cnt(m,DS),[[a,b,int(y)] for (a,b),y in sorted(c.items())],[[0,1]]] for m,c in sorted(g.items(),key=lambda t:(len(t[0]),t[0]))],H0=ro(R0,[[0,1]]),H1=ro(R1,[[1,2]]))
    return dict(J=J,H=H,R0=R0,R1=R1,LINES=LN,DEN=DEN,VAC=VAC,F=F,idx=idx,vec=vec)
def TR(w):
    from gend import trw
    return trw(tuple(map(int,w)))
def all_words(): return {w:build(w,TR(w)) for w in WORDS}
if __name__=='__main__':
    A=all_words()
    for w,b in A.items():
        J=b['J']; json.dump(J,open(P+f'word1/E_{w}.json','w'))
        print(w,'lines',b['LINES'],'powers',b['DEN'],'| at s',len(J['Hs']),'| rest',len(J['H0']),len(J['H1']),'together',len({(tuple(e[1]),tuple(e[2])) for e in J['H0']+J['H1']}),'unmerged',len(b['R0']),len(b['R1']),'| dots up to',max(sum(e[2]) for e in J['Hs']+J['H0']+J['H1']))
    json.dump([b['J'] for b in A.values()],open(P+'word1/words1.json','w'))
