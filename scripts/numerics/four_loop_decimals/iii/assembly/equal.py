"""AssemblyEqual.lean: the equalities of labels, from equal.pkl."""
from equal_labels import *
import textwrap
rep,res,need,rl,rows,slope=pickle.load(open(STORE/'equal.pkl','rb'))
def spanc(us):
    """integers D, C with D*e_j = sum C_ji u_i on the loop part? shape of spanOk"""
    L=len(us)
    for c in itertools.combinations(range(L),3):
        M=[us[i][:3] for i in c]; d=det3(M)
        if d:
            I=inv3(M); D=abs(d); C=[[0]*L for _ in range(3)]
            for j in range(3):
                for l,i in enumerate(c): C[j][i]=int(I[j][l]*D)
            return D,C
G=collections.OrderedDict()
# two labels of the pair c1 were added after the classes were fixed
MORE=[(q,(p,perm(q,p))) for q,p in ((783688300406,508793681527),(783688300422,508793681528))]
for q,v in list(res.items())+MORE:
    if v[0]=='num' or not v[1]: continue
    ls,A,Bi=v[1]; k,k2=q//16**9,v[0]//16**9
    ls=sorted(ls)
    u=[SEC[k][2][i][2] for i,_ in ls]; u2=[SEC[k2][2][i][2] for _,i in ls]
    d1,c1=spanc(u); d2,c2=spanc(u2)
    G.setdefault((k,k2,tuple(ls),str(A),str([r[:3] for r in Bi]),str((d1,d2)),str(c1),str(c2)),[]).append((q,v[0]))
L=[f'(⟨{k}, {k2}, {list(ls)}, {A}, {Bi}, {D}, ({c1}, {c2})⟩, {l})' for (k,k2,ls,A,Bi,D,c1,c2),l in G.items()]
N=30; ch=[L[i:i+N] for i in range(0,len(L),N)]
def wr(t,ind=2): return '\n'.join(textwrap.wrap(t,98,initial_indent=' '*ind,subsequent_indent=' '*(ind+2),break_long_words=False,break_on_hyphens=False))
lic=LICENSE
o=lic+"""public import QED.DimReg.GaussCert.Perm
public import QED.FourLoop.SetThree.Num.AssemblyParts

/-!
# Equal labels of different sectors

The masters of the certificates for the 19 pairs and the labels of the rows are labels of different
sectors. A change of the loop momenta shows that many of them have the same value. `equalData` has
these changes of the momenta, each with the pairs of labels for which it is used; `labelVal_equal`
is the theorem that the labels of a pair have the same value.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

/-- The check of the changes of the momenta with their pairs of labels. -/
def equalOk (l : List (Perm × List (ℕ × ℕ))) : Bool :=
  l.all fun r => r.1.ok prob && (decide (r.1.k < 31) && (decide (r.1.k' < 31) &&
    r.2.all fun u => decide (u.1 / 16 ^ 9 = r.1.k) && (decide (u.2 / 16 ^ 9 = r.1.k') &&
      r.1.fits prob u.1 u.2)))

theorem labelVal_of_equalOk {l : List (Perm × List (ℕ × ℕ))} (h : equalOk l = true) {κ κ' : ℕ}
    (hm : (κ, κ') ∈ l.flatMap Prod.snd) {d T : ℝ} (hd : d ∈ Dims) (hT : 0 < T) :
    labelVal prob d T κ = labelVal prob d T κ' := by
  obtain ⟨r, hr, hu⟩ := List.mem_flatMap.1 hm
  have h1 := List.all_eq_true.1 h r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  obtain ⟨e1, e2, e3, e4⟩ := h1
  obtain ⟨e5, e6, e7⟩ := e4 _ hu
  exact congrArg Complex.re (Perm.value_eq e1 (zero_lt_four.trans hd.1) hT.le
    ((fams _ e2).fine (irr_of_dims hd) hT) ((fams _ e3).fine (irr_of_dims hd) hT) e5 e6 e7)

"""
for i,c in enumerate(ch):
    o+=f'/-- Changes of the momenta, part {i}. -/\ndef equalData{i} : List (Perm × List (ℕ × ℕ)) := [\n'+',\n'.join(wr(x) for x in c)+']\n\n'
    o+=f'theorem equalData{i}_ok : equalOk equalData{i} = true := by decide +kernel\n\n'
o+="""/-- **The changes of the momenta** with their pairs of labels. -/
def equalData : List (Perm × List (ℕ × ℕ)) :=
"""+wr(' ++ '.join(f'equalData{i}' for i in range(len(ch))))+"""

theorem equalOk_append {l l' : List (Perm × List (ℕ × ℕ))} (h : equalOk l = true)
    (h' : equalOk l' = true) : equalOk (l ++ l') = true := by
  rw [equalOk, List.all_append, Bool.and_eq_true]
  exact ⟨h, h'⟩

theorem equalData_ok : equalOk equalData = true :=
"""
t='equalData0_ok'
for i in range(1,len(ch)): t=f'equalOk_append ({t}) equalData{i}_ok' if i>1 else f'equalOk_append {t} equalData1_ok'
o+=wr(t)+"""

/-- **Equal labels**: the two labels of each pair have the same value. -/
theorem labelVal_equal {κ κ' : ℕ} (h : (κ, κ') ∈ equalData.flatMap Prod.snd) {d T : ℝ}
    (hd : d ∈ Dims) (hT : 0 < T) : labelVal prob d T κ = labelVal prob d T κ' :=
  labelVal_of_equalOk equalData_ok h hd hT

/-- The pairs as rows of any order. -/
theorem holds_equal {S : Finset ℝ} {κ κ' : ℕ} (h : (κ, κ') ∈ equalData.flatMap Prod.snd)
    (w : ℤ) : (Row.ofLabel κ [(fun _ _ => 1, κ')] w).Holds prob S :=
  Row.holds_of_eq (Near.of_forall fun _ hd _ hT => labelVal_equal h hd hT) w

end QED.FourLoop.SetThree.Num

end
"""
open(OUT+'AssemblyEqual.lean','w').write(o)
print(len(L),'changes',sum(map(len,G.values())),'pairs',len(ch),'parts',o.count('\n'),'lines',max(map(len,o.split('\n'))))
