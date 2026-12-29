# gen5.py WORD PACK NAME [MODULE]: one run of set 3 as a Lean file for QED/FourLoop/LineTrace/Check.lean (program, tables, words, coefficients, theorem). PACK: labels in the number, e.g. 6,1,2 (0-based).
import sys,itertools
from math import comb
sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/src')); import gen4
def df(n): return 1 if n==0 else 0 if n==1 else (n-1)*df(n-2)
def words(J):
    # the words as in LineTrace.wrun: (c: list of coefficient lists, d, q, w)
    env=[[((),(),(),())]]; op=[()]; fresh=[63]
    def nm(q,w): return tuple(('I',fresh[0]) if z==('I',q) else z for z in w) # a closed index gets a new name, as in Lean
    for a in J.code:
        k=a[0]
        if k=='drop': env[a[1]]=[]; continue
        X=env[a[1]]
        def push(s,z,w): return (z,)+w if s else w+(z,)
        if k=='vec': Y=[(c,d,q,push(a[2],('L',tuple(a[4])),w)) for c,d,q,w in X]
        elif k=='opn': Y=[(c,d,q,push(a[2],('I',a[4]),w)) for c,d,q,w in X]
        elif k=='cls': fresh[0]+=1; Y=[(c,d,(fresh[0],)+q,push(a[2],('I',fresh[0]),nm(a[4],w))) for c,d,q,w in X]
        elif k=='dia': fresh[0]+=1; Y=[(c,d,(fresh[0],)+q,(('I',fresh[0]),)+w+(('I',fresh[0]),)) for c,d,q,w in X]
        elif k=='lin': Y=[((tuple(a[2]),)+c,d,q,w) for c,d,q,w in X]
        elif k=='add': Y=X+env[a[2]]
        elif k=='div': Y=[(c,(a[2],)+d,q,w) for c,d,q,w in X]
        elif k=='ren': Y=[(c,d,q,tuple(('I',a[3]) if z==('I',a[2]) else z for z in w)) for c,d,q,w in X]
        env.insert(0,Y)
    return env[0]
def comb_(G,v,j):
    t={}
    for i,e in v:
        for z,c in G[i][j].items(): t[z]=t.get(z,0)+e*c
    return {z:c for z,c in t.items() if c}
def pairn(G,v,w):
    t={}
    for j,f in w:
        for z,c in comb_(G,v,j).items(): t[z]=t.get(z,0)-f*c
    return sum(abs(c) for c in t.values())
def letterBound(mu,n,v): return 4*df(n)*mu**(v//2)
def bound(mu,t):
    b=1
    for c in t[0]: b*=sum(map(abs,c))
    p=sum(z[0]=='L' for z in t[3]); c=len(t[3])-p
    return b*sum(comb(p,k)*letterBound(mu,c+k,k) for k in range(p+1))
def enumP(ls,n):
    if not ls: return [()]
    return [(e,)+t for e in range(n+ls[0]+1) for t in enumP(ls[1:],n-max(e-ls[0],0))]
def weights(ls,n):
    """small places: greedy, best over a few choices"""
    best=None
    for perm in itertools.permutations(range(len(ls))):
        l=[ls[i] for i in perm]; w=[]
        for r in range(len(l)):
            S=[(sum(a*b for a,b in zip(w,t[:-1])),t[-1]) for t in enumP(l[:r+1],n)]; x=1
            while len({a+x*b for a,b in S})<len(S): x+=1
            w.append(x)
        S=enumP(l,n); m=max(sum(a*b for a,b in zip(w,t)) for t in S); k=[0]*len(ls)
        for i,x in zip(perm,w): k[i]=x
        if best is None or m<best[0]: best=(m,k,len(S))
    return best
class K: pass
def layout(J,W_,pack):
    s=K(); N=J.N; s.den=[max(t[1].count(z) for t in W_) for z in range(N)]
    nl=[sum(z[0]=='L' for z in t[3]) for t in W_]; ni=[len(t[3])-x for t,x in zip(W_,nl)]
    s.n=max(nl)//2; s.a=max(sum(len(c)-1 for c in t[0])+i//2 for t,i in zip(W_,ni))
    s.S=sorted({z[1] for t in W_ for z in t[3] if z[0]=='L'}); s.mu=max(pairn(J.G,v,w) for v in s.S for w in s.S)
    s.B=sum(bound(s.mu,t) for t in W_)
    s.P=list(pack); ls=[s.den[z] for z in s.P]; s.m,s.w,s.cnt=weights(ls,s.n)
    s.K=[z for z in range(N) if z not in pack]; return s
def target(J):
    T={}
    for (e,m),c in J.tgt.items():
        q=sum(e); c=c*2**q if q>=0 else c//2**-q if c%2**-q==0 else 1/0
        assert c%8==0; T.setdefault(e,{})[m]=c//8
    return T
def main(w,pack,name,mod):
    l=next(l.split() for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/log/setjobs.txt')) if l.startswith('211 '+w+' ')); J=gen4.job(w,l[3],l[2]); W_=words(J); T=target(J)
    pt=lambda x:['.ph %d'%(ord(c)-65) for c in x]; PL=[(c,pt(J.word[:m+1])+['.probe']+pt(J.word[m+1:])) for m,c in enumerate(J.WT) if c]
    print(HEAD%{'w':w,'name':name}+emit(J,W_,T,pack,w,name,PL,{a:n for a,n in zip(J.act,J.li)})+'\nend\n',end='')
HI='''/-- For each word its partner among the terms of the lines, the first letter, and the direction. -/
def hints : List (ℕ × ℕ × Bool) := [%s]

'''
def emit(J,W_,T,pack,w,name,PL,num,F=''):
    s=layout(J,W_,pack)
    size=sum(abs(c) for y in T.values() for c in y.values()); s.W=1
    while s.B+4*size>=4*2**s.W: s.W+=1
    U=s.W*(s.a+1); NB=U*(s.m+1)+1; NB+=1-NB%2; s.N=NB
    kw={z:16**i for i,z in enumerate(s.K)}; pw=dict(zip(s.P,s.w)); ln={z:s.den[z] for z in range(J.N)}
    print(w,'words',len(W_),'places',s.cnt,s.m+1,'weights',s.w,'den',ln,'W',s.W,'a',s.a,'n',s.n,'mu',s.mu,'bits',NB,'terms',len(T),file=sys.stderr)
    cmpo=lambda v:''.join('.cons %d %d ('%(i,int(e<0)) for i,e in v)+'.nil'+')'*len(v)
    def dot(t): it=[(int(c<0),0 if z<0 else kw.get(z,0),abs(c),0 if z<0 else U*pw.get(z,0)%NB) for z,c in sorted(t.items())]; return ''.join('.cons %d %d %d %d ('%x for x in it)+'.nil'+')'*len(it)
    def dots(v):
        it=[(j,comb_(J.G,v,j)) for j in range(5)]; it=[x for x in it if x[1]]
        return ''.join('.cons %d (%s) ('%(j,dot(t)) for j,t in it)+'.nil'+')'*len(it)
    V=lambda v:'.mk (%s) (%s)'%(cmpo(v),dots(v)); ops=lambda o:''.join('.cons %d 0 ('%q for q in o)+'.nil'+')'*len(o)
    vs={}; FA=F; F=[]; k0=sum(s.den[z]*kw[z] for z in s.K)
    pr=lambda v:'['+', '.join('(%d, %d)'%x for x in v)+']'
    for v in s.S: vs[v]=len(vs)
    for a in J.code:
        k=a[0]; x=list(a[1:])
        if k=='vec': x[3]=vs[tuple(a[4])]
        if k=='lin': x=[a[1]]+list(a[2])
        F.append(','.join([{'vec':'v','opn':'o','cls':'c','dia':'d','lin':'l','add':'a','div':'q','ren':'r','drop':'x'}[k]]+[str(int(z)) for z in x]))
    def wrap(items,width=100):
        o=[]; cur=''
        for x in items:
            if cur and len(cur)+1+len(x)>width: o.append(cur); cur=''
            cur+=(' ' if cur else '')+x
        o.append(cur); return '\n'.join(o)
    g={}
    for e,y in T.items():
        k=sum((e[z]+s.den[z])*kw[z] for z in s.K); c=sum((e[z]+s.den[z])*16**i for i,z in enumerate(s.P)); g.setdefault(k,[]).append((c,[y.get(m,0) for m in range(max(y)+1)]))
    G=['%d:%s'%(k,';'.join(','.join(map(str,[c]+x)) for c,x in sorted(v))) for k,v in sorted(g.items())]
    Z=J.N
    vec=lambda a:pr([(0,1)]+[(i+1,1) for i in range(4) if a>>i&1]); NUM=sorted({'(%s, %d)'%(vec(a),n) for a,n in num.items()}); PL=['(%d, [%s])'%(c,', '.join(v)) for c,v in PL]
    o="""/-- The momenta of the lines. -/
def lines : List (List (ℕ × ℤ)) := [%s]

/-- The scalar products of `p, k₁, …, k₄` as linear forms in half the labels. -/
def gram : Gram := gramOf [
%s]

/-- The places of the variables. -/
def lay : Lay where
  K := %s
  P := [%s]
  a := %d
  n := %d
  W := %d
  N := %d

/-- The program. -/
def code : List QED.FourLoop.LineTrace.Ins := code%% codeOf lines "
%s"

/-- The words. -/
noncomputable def ws : List Term := words%% code

/-- The program of the kernel. -/
noncomputable def prog : Prog := prog%% (lay.tab %d gram) lay.k0 code

/-- The generators. -/
noncomputable def basis : ℕ → V := basis%% lay.tab %d gram

/-- **The coefficients of the sum of the traces.** -/
noncomputable def target : Target := target%% targetOf "
%s"
/-- The numbers of the lines. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  %s].lookup v).getD 0

/-- The electron lines with the weights of the places of the external vertex. -/
def places : List (ℤ × List Point) := [
  %s]
"""%(',\n  '.join(pr(v) for v in s.S),',\n'.join('  ['+',\n   '.join(pr(sorted((z+1,c) for z,c in J.G[i][j].items())) for j in range(5))+']' for i in range(5)),
      pr([(z+1,s.den[z]) for z in s.K]),', '.join('(%d, %d, %d)'%(z+1,s.den[z],x) for z,x in zip(s.P,s.w)),s.a,s.n,s.W,NB,wrap(F),Z,Z,wrap(G),',\n  '.join(NUM),',\n  '.join(PL))
    o+="""
theorem words_code : words code = some ws := by decide +kernel

theorem compile_code : (lay.tab %d gram).compile code [⟨[], lay.k0⟩] = some prog := by
  decide +kernel

theorem basis_eq : ∀ i < 5,
    basis i = .mk (compOf [(i, 1)]) ((lay.tab %d gram).dots [(i, 1)]) := by decide +kernel

theorem side : Side lay %d gram ws lines %d target := by constructor <;> decide +kernel

theorem run_eq : lay.run basis prog %d target = true := by decide +kernel

theorem reads : Reads num %s places ws := by constructor <;> decide +kernel

/-- **The Pauli projection of the electron lines.** -/
theorem reading_places {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * reading (dataAt δ u gram) num x.2).sum =
      ((%s : List ℕ).map (dataAt δ u gram).inv).prod *
        (4 * lay.valueAt target δ u) :=
  reading_eq (gramOf_zero (by decide) (by decide)) rfl words_code reads side basis_eq
    compile_code run_eq δ u

end %s
"""%(Z,Z,Z,s.mu,int(NB/1.58),J.li,J.li,name)
    if FA: o=o.replace('Reads num %s places'%J.li,'FactorReads num %s hints places'%J.li).replace('theorem reads',HI%', '.join('(%d, %d, %s)'%(a,b,str(c).lower()) for a,b,c in J.hints)+'theorem reads').replace('reading_places','value_places').replace('* reading (dataAt','* lineValue (dataAt').replace('reading_eq','factor_eq').replace('The Pauli projection of the electron lines','The value of the factor')
    return o
HEAD="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Reading
public meta import QED.FourLoop.LineTrace.Text

/-!
# The traces of the chord word %(w)s of group V

Generated by a program (`plans/v/traces/src/gen5.py`). The photons have the letters of the host. The
kernel multiplies the matrices out along the open line, for all places of the transfer at once.

* `places`: the electron lines with the external vertex, with weights;
* `reading_places`: **their Pauli projection is the polynomial with the coefficients `target`**.
-/

@[expose] public section

open QED.FourLoop.LineTrace QED.FourLoop.LineTrace.Kernel

namespace %(name)s

"""
if __name__=='__main__': main(sys.argv[1],[int(x) for x in sys.argv[2].split(',') if x],sys.argv[3],None)
