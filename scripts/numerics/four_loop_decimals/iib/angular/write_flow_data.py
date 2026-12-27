"""Writes TwinSpaceFlowData.lean and TwinSpaceFlowValue.lean.  usage: write_flow_data.py OUTDIR"""
import sys; sys.dont_write_bytecode=True
import pickle, sympy as sp, textwrap, re
from write_angular_data import ratio, fr, wrap, OPN, S, U, HEAD
D=sys.argv[1]; out=pickle.load(open('flow.pkl','rb')); NAMES=['One','Two','Left','Right','First','Second','Kite']
TXT=['`1/C`','`1/C²`','`A/C`','`B/C`','`1/(A C)`','`1/(B C)`','`1/(A B C)`']
c,X,Y=sp.symbols('c X Y'); Q=sp.expand((S-U)**2+8*(S+U)+16); L=[S,U,c,X,Y]; h=sp.Rational(1,2)
def words(P):
    r=[]
    for e,q in sp.Poly(sp.expand(P),*L).terms():
        l=[i for i in range(5) for _ in range(e[i])]; q=sp.Rational(q); r.append('(%s, [%s])'%(q,', '.join(map(str,l))))
    return '[%s]'%', '.join(r)
f=HEAD%'Certificates for the derivatives of the averages'
P={'n':[],'m':[]}
for a,(n,(rels,qs,co)) in zip(NAMES,out.items()):
    i,j,k=n; F=Q if n==(0,0,2) else sp.Integer(1); T=[]
    if j: T.append((i,j+1,k,-j*(U+Y/2)))
    T.append((i,j,k+1,-k*(U+(c+Y)/2)))
    ts=[]
    for i_,j_,k_,N in T:
        if i_<0: N=N*(S+X); i_=0
        if j_<0: N=N*(U+Y); j_=0
        ts.append('⟨%d, %d, %d, %s⟩'%(i_,j_,k_,words(N*F)))
    x=TXT[NAMES.index(a)]; w=', multiplied by `quad`' if F!=1 else ''
    f+=wrap('terms'+a,'List Term',ts,'The logarithmic derivative in `t` of %s%s.'%(x,w))+'\n'
    cs=[(m,ratio(sp.cancel(e*F))) for m,e in co.items()]; rs=[(r,ratio(sp.cancel(q*F))) for r,q in zip(rels,qs)]
    f+=wrap('coefs'+a,'List ((ℤ × ℤ × ℤ) × Ratio)',['((%d, %d, %d), %s)'%(m+(fr(r),)) for m,r in cs],'Its reduction to the basic averages.')+'\n'
    f+=wrap('rows'+a,'List Row',['⟨%d, %d, %d, %d, %s⟩'%((OPN[op],)+tuple(e)+(fr(r),)) for (op,e),r in rs],'The multipliers of the rotations.')+'\n'
    al=[r for _,r in cs+rs]; print(a,int(sp.ilcm(2,*[r[1] for r in al])),[max(r[2][q] for r in al) for q in range(7)])
f=f.replace('namespace QED.ChainPilot.Twin.Space\n','namespace QED.ChainPilot.Twin.Space.Flow\n').replace('end QED.ChainPilot.Twin.Space\n','')
f+='end QED.ChainPilot.Twin.Space.Flow\nend\n'; open(D+'/TwinSpaceFlowData.lean','w').write(f)
def lean(e):
    n,d=sp.fraction(sp.factor(e)); cst,fl=sp.factor_list(d,S,U); den=[]
    for g,m in fl:
        if sp.expand(g-Q)==0: b='quad s t'
        else:
            if sp.expand(g+(S-U))==0: cst*=(-1)**m; g=S-U
            b=str(g).replace('**','^'); b=b if b in 'st' else '('+b+')'
        den.append(b+('^%d'%m if m>1 else ''))
    num=str(sp.expand(n/cst)).replace('**','^')
    if not re.fullmatch('[0-9a-z]+',num): num='('+num+')'
    if not den: return num
    return num+' / '+(den[0] if len(den)==1 else '(%s)'%' * '.join(den))
EL={(0,0,0):'',(1,0,0):' * phi s',(0,1,0):' * phi t',(1,1,0):' * (phi s * phi t)'}
g=[]
for q,(a,(n,(_,_,co))) in enumerate(zip(NAMES,out.items())):
    ps=[lean(e)+EL.get(m,' * average %s %s %s s t'%tuple('(%d)'%v if v<0 else v for v in m)) for m,e in co.items()]
    b=' +\n'.join(ps); b=b.replace('quad s t','quad~s~t').replace(' s t +','~s~t~+'); b='\n'.join(l for x in b.split('\n') for l in textwrap.wrap(x,92,initial_indent='      ',subsequent_indent='        ')).replace('~',' ')
    use=[x for m,x in (((0,0,0),'averages.one s t hs ht'),((1,0,0),'averages.first s t hs ht'),((0,1,0),'averages.second s t hs ht'),((1,1,0),'averages.both s t hs ht')) if m in co]
    g.append('/-- The derivative of the average of %s. -/\ntheorem speed%s (hs : 0 < s) (ht : 0 < t) : speed %d s t = (\n%s) / t := by\n  simp only [speed, scale, coefs, coefs%s, reduced, Ratio.eval, List.map,\n    List.sum_cons, List.sum_nil, Fin.isValue, Matrix.cons_val, %s]\n  push_cast\n  simp only [div_eq_mul_inv, mul_inv]\n  ring\n'%(TXT[q],a,q,b,a,',\n    '.join(use)))
H=HEAD.replace('TwinSpaceBase','TwinSpaceFlow\nimport Mathlib.Tactic.Ring')%'The derivatives of the seven averages written out'
H=H.replace('namespace QED.ChainPilot.Twin.Space\n','namespace QED.ChainPilot.Twin.Space.Flow\n\nvariable {s t : ℝ}\n')
open(D+'/TwinSpaceFlowValue.lean','w').write(H+'\n'.join(g)+'\nend QED.ChainPilot.Twin.Space.Flow\nend\n')
