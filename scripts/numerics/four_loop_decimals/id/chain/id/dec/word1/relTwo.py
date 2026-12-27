"""Prints Num/Rel/SectorsTwo.lean (no argument) or Num/Rel/SectorsOne.lean (argument 1)."""
import sys,itertools
sys.path[:0]=['@W@/cone']
from game import facets
from cone import cert as cone
SEC=[([(0,[1,0,0]),(1,[0,1,0]),(1,[1,-1,0])],[(0,2),(1,2)]),
 ([(0,[1,0,0]),(1,[0,1,-1]),(1,[0,1,0]),(1,[1,-1,0])],[(0,2)]),
 ([(0,[1,0,0]),(1,[0,1,-1]),(1,[0,1,0]),(1,[1,-1,0]),(1,[1,-1,1])],[]),
 ([(0,[1,0,0]),(1,[0,1,-1]),(1,[0,1,0]),(1,[1,-1,1])],[(0,1)]),
 ([(1,[0,1,0]),(1,[1,0,0])],[(0,1),(0,2),(1,2)]),
 ([(0,[1,0,0]),(1,[0,1,0]),(1,[1,-1,-1])],[(0,1),(0,2)]),
 ([(1,[0,1,-1]),(1,[0,1,0]),(1,[1,0,0])],[(0,1),(0,2)]),
 ([(1,[0,1,-1]),(1,[0,1,0]),(1,[1,0,-1]),(1,[1,0,0])],[(0,1)])]
NAME=['the lines at rest','the lines of the words 00113, 00131, 00311 and 03011','the lines of the words 01013, 01031, 01301 and 03101','the lines of the words 01103, 01130, 01310 and 03110',
 'two tadpoles','three lines with the external momentum','a bubble and a tadpole','two bubbles']
L=2
if sys.argv[1:]==['1']: L=1; SEC=[([(1,[1,-1]),(1,[1,0])],[]),([(1,[1,0])],[(0,1)])]; NAME=['two lines','one line']
li=lambda l:'['+', '.join(map(str,l))+']'
def wrap(s,n=98,ind='  '):
    out=[];cur=''
    for w in s.split(' '):
        if cur and len(cur)+1+len(w)>n: out.append(cur); cur=ind+w
        else: cur=cur+' '+w if cur else w
    return '\n'.join(out+[cur])
def det(A):
    if len(A)==1: return A[0][0]
    return sum((-1)**j*A[0][j]*det([r[:j]+r[j+1:] for r in A[1:]]) for j in range(len(A)))
def span(us):
    for c in itertools.combinations(range(len(us)),L):
        A=[us[i][:L] for i in c]; D=det(A)
        if D: break
    adj=[[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]] if L==2 else [[1]]
    C=[[adj[a][c.index(i)] if i in c else 0 for i in range(len(us))] for a in range(L)]
    for a in range(L):
        for j in range(L): assert sum(C[a][i]*us[i][j] for i in range(len(us)))==(D if a==j else 0)
    return D,C
def fam(k):
    ln=SEC[k][0]; n=len(ln); U={};F={}
    for r,D in ((L,U),(L+1,F)):
        for c in itertools.combinations(range(n),r):
            x=det([ln[i][1][:r] for i in c])**2
            if x: D[tuple(int(i in c) for i in range(n))]=[x] if r==L else [0,x]
    for e,(x,) in U.items():
        for i in range(n):
            if ln[i][0]: f=tuple(a+(b==i) for b,a in enumerate(e)); F.setdefault(f,[0,0])[0]+=x*ln[i][0]
    E=sorted(U)+sorted(F); fa=[tuple(mu)+(-m,) for mu,m in facets(E)]
    u0,st,V=cone(n,L+1,E,fa); UU=fa+[u for u in u0 if u not in fa]; w=[sum(e[i] for e in E) for i in range(n)]; D,C=span([v for _,v in ln])
    print(k,'lines',n,'exponents',len(E),'rows',len(UU),'steps',len(st),file=sys.stderr)
    return f'''/-- The polynomials of the sector {k}. -/
{wrap(f'def tab{k} : Tab := ⟨'+li(f'({li(e)}, {U[e][0]})' for e in sorted(U))+', '+li(f'({li(e)}, {F[e][0]}, {F[e][1]})' for e in sorted(F))+'⟩')}

/-- The rows of the sector {k}. -/
{wrap(f'def rows{k} : List (List ℤ) := '+li(map(li,UU)))}

/-- The completeness of the rows of the sector {k}. -/
{wrap(f'def cone{k} : List (List ℤ × List (List ℤ)) := '+li(f'({li(p)}, {li(map(li,W))})' for p,W in st))}

{wrap(f'/-- The sector {k}, {NAME[k]}, has common rows for all positive values of the parameter. -/',ind='')}
theorem fams{k} : prob.Fams {k} :=
  Prob.fams_of_ok (τ := tab{k}) (U := rows{k}) (w := {li(w)})
    (h := {len(E)}) (C := cone{k}) (D := {D})
    (A := {li(map(li,C))})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le
'''
def var(k,h):
    ln,ds=SEC[k]
    if h<len(ln): return ln[h][0],0,ln[h][1],ln[h][1]
    i,j=ds[h-len(ln)]; return 0,0,[2*(a==i) for a in range(L+1)],[int(a==j) for a in range(L+1)]
if __name__=='__main__':
    V=[]
    for k,(ln,ds) in enumerate(SEC): V.append(f'⟨{len(ln)}, {len(ds)}, {li(f"⟨{a}, {b}, {li(u)}, {li(v)}⟩" for a,b,u,v in (var(k,h) for h in range(len(ln)+len(ds))))}⟩')
    S=[f'⟨{L}, {li(f"({m}, {li(v)})" for m,v in ln)}, {li(f"({a}, {b})" for a,b in ds)}⟩' for ln,ds in SEC]
    nl='\n'
    NS='RelTwo' if L==2 else 'RelOne'; TITLE='# The sectors with two loop momenta' if L==2 else '# The sectors with one loop momentum'
    DOC='''The lines and numerators of the sectors of the words with one photon and one mass insertion (0 to
3) and of their relations (4 to 7), and the common rows of their polynomials. The numerators are
the doubled scalar products `2 p i · p j`; then all relations have integer coefficients.
`prob_good`: all labels of these sectors have values.
''' if L==2 else '''The two sectors with one loop momentum and the common rows of their polynomials. `prob_good`: all
labels of these sectors have values.
'''
    print(f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope
public import QED.FourLoop.SetOneD.Num.Rel.Good

/-!
{TITLE}

{DOC}-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.{NS}

/-- **The sectors.** The second variable is the square of the external momentum. -/
{wrap(f'def prob : Prob := ⟨{L}, 0, 1, '+li(V)+'⟩')}

/-- The sectors as lines and scalar products. -/
{wrap('def sectors : List Sector := '+li(S))}

theorem prob_sq {{t : ℝ}} : prob.sq t = t := by simp [Prob.sq, prob]

{nl.join(fam(k) for k in range(len(SEC)))}
theorem same_sectors : Rel.Same prob sectors := by
  constructor <;> decide +kernel

theorem prob_fams : ∀ k < prob.secs.length, prob.Fams k := by
  intro k hk
  have hk' : k < {len(SEC)} := hk
  interval_cases k
{nl.join(f'  · exact fams{k}' for k in range(len(SEC)))}

theorem prob_le (k : ℕ) : (prob.sec k).N + (prob.sec k).M ≤ 9 := by
  by_cases hk : k < {len(SEC)}
  · have h : ∀ k < {len(SEC)}, (prob.sec k).N + (prob.sec k).M ≤ 9 := by decide +kernel
    exact h k hk
  · have h : prob.secs.length = {len(SEC)} := rfl
    rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

/-- **All labels of the sectors have values.** -/
theorem prob_good {{d s : ℝ}} (hd : d ∈ Dims) (hs : 0 < s) : prob.Good d s where
  pos := by have := hd.1; linarith
  irr := Rel.irr_of_mem hd
  nonneg := hs.le
  le := prob_le
  fine := fun k hk => (prob_fams k hk).fine (Rel.irr_of_mem hd) hs

end QED.FourLoop.QuenchedLoop.Num.{NS}
end''')
