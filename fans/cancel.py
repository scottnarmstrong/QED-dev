"""For each forest and each lifted soft block: raw(alpha with the soft-block lines rescaled)/raw(alpha) must equal [lN/lU^m] ratio (power -(m-2)-d/2 of lU for general d). Then lN cancels and the term is N U^-(m-2) U^-d/2 x rest."""
import os,sys,random
fam,dim=sys.argv[1],sys.argv[2]; os.environ['DIMD']=dim; os.chdir('work'); sys.path.insert(0,'.'); so=sys.stdout; sys.stdout=open(os.devnull,'w'); sys.argv=['scan.py',fam,'2','0/1']; s=open('scan.py').read(); exec(s[:s.index("t0=time.time(); ps,specs=polys(fo)")]); sys.stdout=so
rg=random.Random(11); Z9=[0]*9; ok=nt=0; bad=[]
def pv(Q,ln,al): return sum(c*__import__('math').prod(pow(al[l],e,P) for e,l in zip(m,ln))%P for m,c in Q.items())%P
def lead_val(F_,els_,mu):
    rr,al,dd=forest.raw(F_,els_,Z9,1,2,tuple(mu))
    if rr is None:
        r8=[forest.raw(F_,els_,Z9,sd,8,tuple(mu))[0] for sd in (1,2,3)]
        assert all(x is None or not any(x[1]) for x in r8),('nonzero',els_,r8); return 'zero'
    return None if rr is None else (rr[0],rr[1][0],al)
for t in fo:
    irb=[b for b in blocks(f,t) if any(x.kind=='IR' and b<=x.set for x in t) and not shb(b,t)]
    for b in irb:
        q=SB[tuple(sorted(b))]; cases=[('graph',f,t)]
        if SEL and e[SEL] in t: cases.append(('insertion',fI,tuple(eR[x.name] for x in t if x.name!=SEL)))
        for lab,F_,el in cases:
            for trial in range(2):
                m1=[1]*9; m1b=[1]*9
                for l in range(9):
                    if l not in b: m1[l]=m1b[l]=rg.randrange(2,10**6)
                for l in b: m1b[l]=rg.randrange(2,10**6)
                A=lead_val(F_,el,m1); B=lead_val(F_,el,m1b); nt+=1
                if A=='zero' or B=='zero':
                    assert A==B; nz=globals().get('nz',0)+1; continue
                a0=[x for x in A[2]]; a1=B[2]; same=a0==a1
                if same: a0=[x*y%P for x,y in zip(a0,m1)]; a1=[x*y%P for x,y in zip(a1,m1b)]     # al returned without mu
                f_=lambda al:pv(q['lN'],q['ln'],al)*pow(inv(pv(q['lU'],q['ln'],al)),q['m'],P)%P
                r1=B[1]*inv(A[1])%P; r2=f_(a1)*inv(f_(a0))%P; hu=npow([pv(q['lU'],q['ln'],a1)*inv(pv(q['lU'],q['ln'],a0))%P]+[0]*(K-1),-HD)[0]
                if r1==r2 and A[0]==B[0]: ok+=1
                else: bad.append((''.join(x.name for x in t),tuple(sorted(b)),lab,same,A[0],B[0]))
print('f3'+fam,'d',dim,'tests',nt,'exact',ok,'raw term identically zero',globals().get('nz',0),'bad',bad[:5],flush=True); f.p.kill()
