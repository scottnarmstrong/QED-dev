"""f3g as a density in atoms: polynomials in a0..a6 (dict exps->int), atoms name->(N,P-name), terms"""
from gauss import *
import itertools
n=7; FD=FX('g'); V=FD['f']['V']; m2=FD['f']['m2']; NU=FD['f']['nu'][:7]
def var(i): return {tuple(int(i==j) for j in range(n)):1}
ONEp={(0,)*n:1}
def padd(*ps):
    r={}
    for p in ps:
        for k,c in p.items(): r[k]=r.get(k,0)+c
    return {k:c for k,c in r.items() if c}
def psc(p,c): return {k:v*c for k,v in p.items()} if c else {}
def pmul(p,q):
    r={}
    for a,c in p.items():
        for b,e in q.items(): k=tuple(x+y for x,y in zip(a,b)); r[k]=r.get(k,0)+c*e
    return {k:c for k,c in r.items() if c}
def lin(co): return padd(*[psc(var(l),c) for l,c in co.items()]) if co else {}
def block(loops,lines):
    """U, adj (cov numerators), n (mean numerators), F  of a block"""
    M=[[lin({l:V[l][a]*V[l][b] for l in lines}) for b in loops] for a in loops]; b=[lin({l:V[l][a]*V[l][3] for l in lines}) for a in loops]; k=len(loops)
    def det(I,J):
        if not I: return ONEp
        r={}
        for t,j in enumerate(J): r=padd(r,psc(pmul(M[I[0]][j],det(I[1:],J[:t]+J[t+1:])),(-1)**t))
        return r
    al=tuple(range(k)); U=det(al,al); adj=[[psc(det(tuple(i for i in al if i!=q),tuple(j for j in al if j!=p)),(-1)**(p+q)) for q in al] for p in al]
    nn=[padd(*[pmul(adj[i][j],b[j]) for j in al]) for i in al]
    F=padd(pmul(U,lin({l:m2[l]-V[l][3]**2 for l in lines})),*[pmul(b[i],nn[i]) for i in al]); return U,adj,nn,F
P={'1':ONEp}; AT_={}      # atoms
def blk(tag,loops,lines,cov,mean):
    U,adj,nn,F=block(loops,lines); P['U'+tag]=U; P['F'+tag]=F
    for (i,j),nm in cov.items(): AT_[nm]=(adj[i][j],'U'+tag)
    for i,nm in mean.items(): AT_[nm]=(nn[i],'U'+tag)
blk('G',(0,1,2),range(7),{(0,0):'r00',(0,1):'r01',(0,2):'r02',(1,1):'r11',(1,2):'r12',(2,2):'r22'},{0:'m0',1:'m1',2:'m2'})
blk('2',(0,1),(0,1,3,4,6),{(0,0):'e00',(0,1):'e01',(1,1):'e11'},{0:'f0',1:'f1'})
UA=padd(var(2),var(5)); P['UA']=UA; AT_['q']=(ONEp,'UA'); AT_['x']=(var(5),'UA')
P['FA']=pmul(var(5),var(5))      # on-shell block A: F_A/U_A with p^2=-1 : checked below against the scan's UF
blk('P',(1,2),(1,2,4,5,6),{(0,0):'P11',(0,1):'P12',(1,1):'P22'},{}); blk('Q',(0,2),(0,2,3,4,5),{(0,0):'Q11',(0,1):'Q12',(1,1):'Q22'},{})
blk('03',(0,),(0,3),{(0,0):'g0'},{0:'h0'}); blk('16',(1,),(1,6),{(0,0):'g1'},{0:'h1'})
blk('146',(1,),(1,4,6),{(0,0):'tP'},{}); blk('034',(0,),(0,3,4),{(0,0):'tQ'},{})
for nm,ls in (('G',range(7)),('2',(0,1,3,4,6)),('A',(2,5)),('03',(0,3)),('16',(1,6))):   # compare U,F with the scan's block polynomials
    b=tuple(ls); U_,F_=FD['UF'][b]; em=lambda q:{tuple(e[b.index(i)] if i in b else 0 for i in range(n)):c for e,c in q.items() if c}
    assert em(U_)==P['U'+nm] and em(F_)==P['F'+nm],nm
for i in range(3): P['a%d'%i]=var(i)
def Uprod(*k):
    nm='*'.join(k); r=ONEp
    for t in k: r=pmul(r,P['U'+t])
    P['U:'+nm]=r; return 'U:'+nm
S=lambda *ls:[('a%d'%l,'1') for l in ls]; Fb=lambda *k:[('F'+t,'U'+t) for t in k]
raw=pickle.load(open('terms_g.pkl','rb'))
def num(D,ren={}):
    """AT dict -> {monomial (sorted ((atom,pow),..)) : {dpow:Fraction}}"""
    from fractions import Fraction as Fr
    r={}
    for e,(p,q) in D.items():
        m=tuple(sorted((ren.get(nm,nm),k) for nm,k in zip(AN[1:],e[1:]) if k)); r.setdefault(m,{}); r[m][e[0]]=r[m].get(e[0],0)+Fr(p,q)
    return r
ATd=lambda P_:{tuple(map(int,e)):(int(c.p),int(c.q)) for e,c in P_.to_dict().items()}
fromd=lambda D:AT.from_dict({e:fmpq(*c) for e,c in D.items()})
d=a_['d']; x=a_['x']; q=a_['q']; I2=2*fromd(raw['I']); fw=q*(1+(d*d-4)*fmpq(1,4)*x); rh=x*(1+(d-2)*half*x)*(2-x)
D3=[Dpol(V[l],m2[l]) for l in (3,4,6)]; L346=scal(stein(toX(D3[0]*D3[1]*D3[2]),(0,1),{0:{'p':-a_['f0']},1:{'p':-a_['f1']}},{(0,0):a_['e00'],(0,1):a_['e01'],(1,1):a_['e11']}))
cD=fromd(raw['Draw'][(0,0,0,0,0,0,2,1,0)])*fmpq(-1,8); cAD=fromd(raw['ADraw'][(0,0,0,0,0,0,2,1,0)])*fmpq(-1,8)
rP=dict(s11='P11',s12='P12',s22='P22',r0='g0',n0='h0',t11='tP'); rQ=dict(s11='Q11',s12='Q12',s22='Q22',r0='g1',n0='h1',t11='tQ')
# terms: name, class of U, exponent pieces, numerator, sign
TERMS=[('1',Uprod('G'),Fb('G'),num(raw['1']),1),('P',Uprod('P','03'),S(1,2)+Fb('03'),num(raw['P'],rP),-1),('Q',Uprod('Q','16'),S(0,2)+Fb('16'),num(raw['Q'],rQ),-1),
 ('A',Uprod('A','2'),S(2)+Fb('2'),num(raw['A']),-1),('A:os',Uprod('A','2'),Fb('A','2'),num(ATd(I2*(fw+rh))),-1),('A:fw',Uprod('A','2'),S(2)+Fb('2'),num(ATd(I2*fw)),1),
 ('PA',Uprod('A','146','03'),S(2,1)+Fb('03'),num(raw['PA'],rP),1),('QA',Uprod('A','034','16'),S(2,0)+Fb('16'),num(raw['QA'],rQ),1),
 ('D',Uprod('A','2'),Fb('A','2'),num(ATd(cD*L346)),-1),('AD',Uprod('A','2'),S(2)+Fb('2'),num(ATd(cAD*L346)),1)]
RAYS=[tuple(map(int,l.split())) for l in open('../../rays/rays/g.txt')]
def order(p,w): return min(sum(a*b for a,b in zip(e,w)) for e in p)
