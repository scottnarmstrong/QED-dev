"""Missing forests {D,P}, {C_s,P} (soft photon inside the two-loop UV block P), f3i and f3j: order of the undamped UV term (sharp exponential
left outside, as in rule 1) along soft rays. Run inside a copy of sharp/ (422fb2d): h3_pfor.py fam d
Order = order of alpha^nu U^-2 E[N] of the term (forest.raw, measure included): <= 0 would need a soft letter, > 0 means T_X(T_S N) = 0."""
import sys,os,itertools; sys.path.insert(0,'.'); x,d=sys.argv[1:3]; os.environ['DIMD']=d; sys.argv=['scan.py',x,'0','0/1']
import scan as Z
from scan import *
el=Z.e; f=Z.f; P_=el['P']
UVn=[n for n in Z.names if all(el[c].kind=='UV' for c in n if c!='1')]
withP=[n for n in UVn if 'P' in n]
ph=[l for l in f.L if l<3]; ele=[l for l in f.L if l>=3]
rays={}
if 'D' in el: rays['u_D']=list(el['D'].u)
for s in ph:
    if s in P_.set:
        for k in range(0,3):
            for E in itertools.combinations([e for e in ele if e in P_.set],k):
                w=[0]*9; w[s]=-2
                for e in E: w[e]=-1
                rays['photon %d soft, electrons %s'%(s,E)]=w
for S2 in itertools.combinations(ph,2):
    if not set(S2)&P_.set: continue
    for k in range(0,4):
        for E in itertools.combinations(ele,k):
            w=[0]*9
            for s_ in S2: w[s_]=-2
            for e in E: w[e]=-1
            rays['photons %s soft, electrons %s'%(S2,E)]=w
def o(n,w):
    t=tuple(el[c] for c in n if c!='1'); r=Z.tseries(f,t,w,1)
    return None if r is None else r[0]
print('f3'+x,'d',d,'P =',sorted(P_.set),'UV terms with P:',withP)
worst=99
for nm,w in rays.items():
    ob=o('1',w); op={n:o(n,w) for n in withP}; m=min([v for v in op.values() if v is not None],default=99); worst=min(worst,m)
    print('  %-44s bare %s   terms with P: %s'%(nm,ob,op)) if (m<=2 or (ob is not None and ob<=0)) else None
print('  smallest order of a term with P on these rays:',worst,'->','no soft letter needed (all > 0)' if worst>0 else 'SOFT LETTER NEEDED'); print('  rays tested',len(rays),'(printed: rays where a P-term has order <= 2 or the bare density order <= 0; None = no term up to the cut, order > 2)')
