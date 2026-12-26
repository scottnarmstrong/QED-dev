/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedCheck
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All source contributions outside the zero-level rows are lower-order functions
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


theorem total_key {α β : Type} {s t : List α} {f : α → ℂ} {u : α → β}
    (h : ∀ a b, u a = u b → f a = f b) (hp : (s.map u).Perm (t.map u)) :
    (s.map f).sum = (t.map f).sum := by
  classical
  let W : β → ℂ := fun y => if g : ∃ z, u z = y then f g.choose else 0
  have he : f = W ∘ u := by
    funext a
    simp only [W,Function.comp_apply,dite_eq_left (show ∃ z, u z = u a from ⟨a,rfl⟩)]
    exact h a _ (Exists.choose_spec (show ∃ z, u z = u a from ⟨a,rfl⟩)).symm
  rw [he,←List.map_map,←List.map_map]
  exact (hp.map W).sum_eq

theorem blend_sum {α : Type} (s : List α) (a b : ℂ) (f g h : α → ℂ) :
    (s.map fun r => 2*(a*f r+b*g r+h r)).sum =
      2*(a*(s.map f).sum+b*(s.map g).sum+(s.map h).sum) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

variable (P : Params) (Φ : Lepton.Flavors Fields) (D : Ct) (X : External nf na)
    {m : ℕ} {T : Table nf na k} {U : Table nf na l}

def twoSum (_U : Table nf na l) :=
  Graded.onePIPart P Φ (cleared D 1) nf na l X.pOut X.pIn X.kIn X.α X.β X.μ

def correction (m : ℕ) (U : Table nf na l) := combine P Φ D m
  (twoSum P Φ off X U) (twoSum P Φ (ordinary P.e D) X U) (twoSum P Φ (shifted m P.e D) X U)

def principal (T : Table nf na k) := ((mainRows T).map (value P Φ D X)).sum

variable [Rooted nf na]

theorem cost (h : Match m T U) (hd : Common D 3) :
    ((extraRows T).map (value P Φ D X)).sum = correction P Φ D X m U := by
  have hu : (((extraRows T).map generated ++ (extraRows T).map generated).map Item.id).Perm
      (needed m U) := by
    rw [List.map_append,List.map_map]
    exact h.exact_count
  have hc := total_key (s:= (extraRows T).map generated ++ (extraRows T).map generated)
    (t:=(rows U).flatMap (expanded m)) (same_price P Φ D X) hu
  have hh : (extraRows T).map (price P Φ D X ∘ generated) =
      (extraRows T).map (value P Φ D X) :=
    List.map_inj_left.mpr fun _ hr => (charges_match P Φ D X hd h.grade.1 (h.high _ hr)).symm
  rw [List.map_append,List.sum_append,List.map_map,hh,← two_mul,Charge.unroll] at hc
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [hc,correction,twoSum,twoSum,twoSum,←two P Φ off X U h.complete h.drop,
    ←two P Φ _ X U h.complete h.drop,←two P Φ _ X U h.complete h.drop,combine,←blend_sum]
  refine congrArg List.sum (List.map_inj_left.mpr fun r hr => ?_)
  exact lift_price P Φ D X m hd h.grade.2 (h.low r hr)

theorem identity (h : Match m T U) (hd : Common D 3) :
    T.inputSum P Φ D X.pOut X.pIn X.kIn X.α X.β X.μ =
      principal P Φ D X T + correction P Φ D X m U := by
  rw [←total,←cost P Φ D X h hd,principal,mainRows,extraRows,add_comm]
  exact Charge.cases_list (rows T) plain (value P Φ D X)

end
end QED.OrderNine.Campaign.Source.Reduction
end
