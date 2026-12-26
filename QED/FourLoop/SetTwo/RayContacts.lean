/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RaySites
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eleven local emissions give a known two-loop multiple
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


namespace Lines

def original := (rows GammaTwo.table).filter (fun r => decide (labels r.2.grad = []))


theorem matched :
    ∀ r ∈ contactRows, (∀ i, erase r.2.grad i = 0) ∧ labels r.2.grad = [0] := by decide +kernel

theorem partner :
    (contactRows.map (Skeleton.key ∘ skeleton)).Perm (original.map (Skeleton.key ∘ skeleton)) := by
  decide +kernel

variable (P : Params) (Φ : Lepton.Flavors Fields) (D : Ct) (X : External 1 1)

theorem ordinary_amount :
    twoSum P Φ (ordinary P.e D) X GammaTwo.table =
    (original.map (amount P Φ (patch P.e D 0) X ∘ skeleton)).sum := by
  rw [twoSum,←two P Φ _ X GammaTwo.table gamma.complete gamma.drop,Charge.cases_list _
    (fun r => decide (labels r.2.grad = []))]
  have hz : ∀ r ∈ rows GammaTwo.table,
      ¬ labels r.2.grad = [] → value P Φ (cleared (ordinary P.e D) 1) X r = 0 := by
    intro r hr h
    obtain ⟨he,h'⟩ := gamma.low _ hr
    rw [step _ _ _ _ (by decide) (ordinary_common _ _) 0 he,(h'.resolve_left h).1,
      ordinary_zero,zero_mul]
  rw [List.sum_eq_zero (fun r hr => by
    obtain ⟨r',hr',h⟩ := List.mem_map.mp hr
    obtain ⟨hm,h'⟩ := List.mem_filter.mp hr'
    rw [← h,hz _ hm (by simpa using h')]),zero_add]
  refine congrArg List.sum (List.map_inj_left.mpr fun r hr => ?_)
  obtain ⟨hm,h⟩ := List.mem_filter.mp hr
  rw [step _ _ _ _ (by decide) (ordinary_common _ _) 0 (gamma.low r hm).1,
    ordinary_patch,of_decide_eq_true h]
  simp only [scalar,List.map_nil,List.prod_nil,one_mul,Function.comp_apply]

theorem contact_price (hd : Common D 3) :
    (contactRows.map (value P Φ D X)).sum =
    (x P Φ D:ℂ) * twoSum P Φ (ordinary P.e D) X GammaTwo.table := by
  have h := total_key (s:=contactRows.map skeleton) (t:=original.map skeleton)
    (fun _ _ => keyed P Φ (patch P.e D 0) X)
    (by simp only [List.map_map]; exact partner)
  rw [ordinary_amount,←List.map_map]
  rw [←h,List.map_map,←List.sum_map_mul_left]
  refine congrArg List.sum (List.map_inj_left.mpr fun r hr => ?_)
  obtain ⟨ha,hb⟩ := matched r hr
  rw [step _ _ _ _ (by decide) hd 0 ha,hb]
  simp [scalar,x]

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end
