"""Split one-loop self-energy faces into the mass-type row m (weight 1+3x, UV log 3/2) and the row w (weight 3x-2, UV log 0); m must be spanned by counterterm diagrams."""
from fac import *
import fac
from softC import means
def contact(ln,nu,p_,fam,terms):
    E_,U=means(fam,nu,[p_.get(l,0) if l is not None else 0 for l in ln],4); return sum(c*E_(l) for l,c in terms.items())*iv(U*U)%PP
def split(x,k,blk,rows=True,n2=8,seed=3):
    f=F_.setdefault(x,Fam(x)); e=els(f)[k]; M,pr,pb,rest=table(f,e,blk,4,n2,seed); g,q=blk
    xs=[p_[q]*iv(p_[g]+p_[q])%PP for p_ in pb]; vs=[pow(p_[g]+p_[q],3,PP) for p_ in pb]
    r=[[v*y%PP for y in row] for v,row in zip(vs,M)]; a,b=xs[0],xs[1]; A=[(1+3*a)%PP,(1+3*b)%PP]; B=[(3*a-2)%PP,(3*b-2)%PP]; dt=iv(A[0]*B[1]-A[1]*B[0])
    m=[(r[0][j]*B[1]-r[1][j]*B[0])*dt%PP for j in range(n2)]; w=[(A[0]*r[1][j]-A[1]*r[0][j])*dt%PP for j in range(n2)]
    ok=all((r[i][j]-m[j]*(1+3*xs[i])-w[j]*(3*xs[i]-2))%PP==0 for i in range(4) for j in range(n2)); return m,w,pr,ok
def rep(x,k,blk,cand,ln,nu):
    m,w,pr,ok=split(x,k,blk); C=[[lowdens(c,nu,[p_.get(l,0) if l is not None else 0 for l in ln]) for p_ in pr] for c in cand]
    rc=rank(C); print('f3'+x,k,'form m(1+3x)+w(3x-2):',ok,'| rank cands',rc,cand,'| with m:',rank(C+[m]),'| with w:',rank(C+[w]),flush=True)
    if rank(C+[m])==rc: # coefficients
        import softC; s,okk,r=softC.lsolve([[C[i][j] for i in range(len(C))]+[m[j]] for j in range(len(m))]); 
        def rat(v):
            for q in range(1,400):
                z=v*q%PP; z=z-PP if z>PP//2 else z
                if abs(z)<10**6: return f'{z}/{q}'
            return v
        print('    m =',{cand[c]:rat(v) for c,v in s.items()})
if __name__=='__main__':
    rep('j','A',(2,5),['2b_all','2b_e','2b_mall'],(0,1,3,4,None),(1,1,3,3,0))
    rep('g','A',(2,5),['2a_all','2a_m'],(0,1,3,4,6),(1,1,2,3,2))
    rep('b','A',(2,6),['2a_all','2a_n'],(0,1,3,4,5),(1,1,2,2,3))
    rep('h','A',(1,4),['2b_all','2b_mout'],(0,2,3,5,None),(1,1,4,2,0))
    rep('h','B',(2,5),['2b_all','2b_mout'],(0,1,3,4,None),(1,1,4,2,0))
    # vertex blocks: one function of the rest = the lower-loop graph
    test('b','B',(0,3,4),['2b_all'],(1,2,5,6,None),(1,1,3,2,0))
    test('a','A',(2,6,7),['2a_all'],(0,1,3,4,5),(1,1,2,2,2)); test('a','B',(0,3,4),['2a_all'],(1,2,5,6,7),(1,1,2,2,2))
    test('i','A',(2,5,6),['2b_all'],(0,1,3,4,None),(1,1,3,2,0)); test('i','B',(1,4,5),['2b_all'],(0,2,3,6,None),(1,1,3,2,0))
    for x,k,b in (('a','P',(1,2,4,5,6,7)),('a','Q',(0,1,3,4,5,6)),('c','P',(1,2,4,5,6,7)),('c','Q',(0,1,3,4,5,6)),('d','P',(1,2,4,5,6,7)),('g','P',(1,2,4,5,6)),('b','P',(1,2,4,5,6))):
        rest=[i for i in F_.setdefault(x,Fam(x)).L if i not in b]; test(x,k,b,['1a_all'],tuple(rest),(1,2))
    # two-loop self-energy blocks: rest on (photon 0, electron 3), nu (1,3); contact labels of the two-loop case
    Y={(1,2):-2,(1,1):1,(0,2):-1}
    for x,b in (('j',(1,2,4,5)),('i',(1,2,4,5,6))):
        f=F_[x]; e=els(f)['P']; M,pr,pb,rest=table(f,e,b,7,7); C=[[lowdens(c,(1,3),[p_[0],p_[3]]) for p_ in pr] for c in ('1a_all','1a_m')]; y=[contact((0,3),(1,3),p_,'1a',Y) for p_ in pr]
        print('f3'+x,'P rank',rank(M),'with {F2_1,F2_1m,contact}:',rank(M+C+[y]),'cands',rank(C+[y]),flush=True)
