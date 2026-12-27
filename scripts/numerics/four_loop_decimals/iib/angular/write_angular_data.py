"""Writes TwinSpaceData.lean and TwinSpaceRows.lean.  usage: write_angular_data.py OUTDIR"""
import sys; sys.dont_write_bytecode=True
import pickle, sympy as sp, textwrap
from margins import load
S,U=sp.symbols('s t')
BASES=[S,U,S+4,U+4,S+U+4,S-U,S+2]
OPN={'R1':0,'R2':1,'R3':2,"R1'":3,"R2'":4,"R3'":5}
def ratio(e):
    e=sp.together(e); n,d=sp.fraction(sp.cancel(e)); pw=[0]*7; n=sp.expand(n)
    cst,fl=sp.factor_list(d,S,U); 
    for f,m in fl:
        for i,b in enumerate(BASES):
            if sp.expand(f-b)==0: pw[i]+=m; break
            if sp.expand(f+b)==0: pw[i]+=m; cst*=(-1)**m; break
        else: raise Exception('denominator %s'%f)
    n=sp.Poly(sp.expand(n/cst),S,U); den=int(sp.ilcm(1,1,*[sp.Rational(c).q for c in n.coeffs()]))
    top=[(int(c*den),i,j) for (i,j),c in n.terms()]
    chk=sum(c*S**i*U**j for c,i,j in top)/(den*sp.prod([b**p for b,p in zip(BASES,pw)])); assert sp.cancel(sp.together(chk-e))==0
    return top,int(den),pw
def fr(r):
    top,den,pw=r; return '⟨[%s], %d, ![%s]⟩'%(', '.join('(%d, %d, %d)'%x for x in top),den,', '.join(map(str,pw)))
def wrap(name,typ,items,doc):
    out=['/-- %s -/'%doc,'def %s : %s := ['%(name,typ)]
    for n,i in enumerate(items):
        tx=i+(',' if n<len(items)-1 else ']')
        out+=textwrap.wrap(tx,98,initial_indent='  ',subsequent_indent='    ',break_long_words=False,break_on_hyphens=False)
    return '\n'.join(out)+'\n'
def rows(P):
    r=[]
    for e,c in sp.Poly(P,*sp.symbols('s t c X Y')).terms():
        l=[i for i in range(5) for _ in range(e[i])]; assert len(l)<=3; r.append('(%s, [%s])'%(sp.Rational(c),', '.join(map(str,l))))
    return '[%s]'%', '.join(r)
MAST=[(0,0,0),(1,0,0),(0,1,0),(1,1,0),(0,0,1),(0,0,2),(-1,0,1),(0,-1,1),(1,0,1),(0,1,1),(1,1,1)]
HEAD='''/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceBase

/-!
# %s
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space

'''
if __name__=='__main__':
    D=sys.argv[1]; o=load(); G=pickle.load(open('graphs2.pkl','rb'))
    s,t,c,X,Y=sp.symbols('s t c X Y')
    raw={k:sp.expand(sum(sp.Rational(int(v.numerator),int(v.denominator))*s**int(e[0])*t**int(e[1])*c**int(e[2])*X**int(e[3])*Y**int(e[4]) for e,v in p.items())) for k,p in G['self'].items()}
    f=HEAD%'The numerators of the four graphs and the reduced coefficients'
    docs={'ladder':'The ladder graph.','self':'The self-energy graph after one integration by parts in the parameter of its first line.','cross':'The crossed graph.','corner':'The corner graph.'}
    for g in ('ladder','self','corner','cross'):
        f+=wrap(g+'Terms','List Term',['⟨%d, %d, %d, %s⟩'%(k+(rows(N),)) for k,N in o[g].items()],docs[g])+'\n'
    f+=wrap('selfRaw','List Term',['⟨%d, %d, %d, %s⟩'%(k+(rows(N),)) for k,N in raw.items()],'The self-energy graph as it comes from the trace.')+'\n'
    certs=pickle.load(open('certs.pkl','rb')); tot=pickle.load(open('tot.pkl','rb'))
    for g in ('ladder','self','corner','cross'):
        res=certs[g][2]; f+=wrap(g+'Coefs','List ((ℤ × ℤ × ℤ) × Ratio)',['((%d, %d, %d), %s)'%(m+(fr(ratio(res[m])),)) for m in MAST if res.get(m,0)!=0],'Coefficients of the angular averages for the %s graph.'%{'self':'self-energy','cross':'crossed'}.get(g,g))+'\n'
    x,y=tot[-1,0,1],tot[0,-1,1]; z=tot.get((0,0,0),0)
    can=[('one',z+(x+y)/2),('peak',(x-y)*(S-U)/2),('phi_s',tot.get((1,0,0),0)),('phi_t',tot.get((0,1,0),0)),('phiphi',tot.get((1,1,0),0)),('W',-(x+y)/2)]+[(str(m),tot.get(m,0)) for m in ((0,0,1),(0,0,2),(1,0,1),(0,1,1),(1,1,1))]
    f+=wrap('totalCoefs','List Ratio',[fr(ratio(e)) for _,e in can],'Coefficients of the complete density in the order `1`, `1 / max s t`, `phi s`, `phi t`,\n`phi s * phi t`, the average of `c / C`, and the five averages of `readings`.')+'\nend QED.ChainPilot.Twin.Space\nend\n'
    open(D+'/TwinSpaceData.lean','w').write(f)
    for n,e in can: print(n,sp.factor(e))
    f=HEAD%'The angular certificates of the four graphs'
    for g in ('ladder','self','corner','cross'):
        rels,qs,_=certs[g]; f+=wrap(g+'Rows','List Row',['⟨%d, %d, %d, %d, %s⟩'%((OPN[op],)+tuple(n)+(fr(ratio(q)),)) for (op,n),q in zip(rels,qs) if q!=0],'Multipliers of the total derivatives for the %s graph.'%{'self':'self-energy','cross':'crossed'}.get(g,g))+'\n'
    f+='end QED.ChainPilot.Twin.Space\nend\n'; open(D+'/TwinSpaceRows.lean','w').write(f)
