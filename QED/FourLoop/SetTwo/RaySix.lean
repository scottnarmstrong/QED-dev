/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayLight
public import QED.FourLoop.SetTwo.RaySites
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification of exactly six retained marks from the odd parents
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

open SetDLink

def reference (i : Fin 6) : Skeleton 1 1 :=
  ⟨7,_,repSD i,repSD_isOnePI i⟩


theorem loop_ids :
    (loopRows.map (Skeleton.key ∘ skeleton)).Perm
      ((List.ofFn reference).map Skeleton.key) := by decide +kernel

theorem loops_bare : ∀ r ∈ loopRows, pure (skeleton r) ∧ labels r.2.grad = [] := by
  decide +kernel

theorem hex_eq (P : Params) (Φ : Lepton.Flavors Fields) (D : Ct) (h : Common D 3)
    (X : External 1 1) :
    (1/I) * (loopRows.map (value P Φ D X)).sum = hex P Φ D X := by
  have he := total_key (s:=loopRows.map skeleton) (t:=List.ofFn reference)
    (fun _ _ => keyed P Φ D X) (by rw [List.map_map]; exact loop_ids)
  rw [List.map_map,List.map_ofFn,List.sum_ofFn] at he
  have hv : loopRows.map (value P Φ D X) =
      loopRows.map (amount P Φ D X ∘ skeleton) := by
    apply List.map_inj_left.mpr
    intro r hr
    obtain ⟨ha,hb⟩ := loops_bare r hr
    rw [simple _ _ _ _ (by decide) h ha D,hb]
    simp [scalar]
  rw [hv,he]
  rfl

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end
