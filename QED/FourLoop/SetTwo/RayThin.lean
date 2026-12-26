/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayVertex
public import QED.FourLoop.SetTwo.RaySix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A zero contribution at the charge projection and 218 remaining direct inputs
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

open QED.Numerical.Level.Ward

variable {P : Params} {D : Ct}

theorem light_family (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ)
    (p : Momentum) (hs : Minkowski.dot p p = -P.m^2) (μ α β : Fin 4) :
    Tendsto (fun ε => output P D loopRows ε p p μ α β)
      (𝓝[>] 0) (𝓝 0) := by
  refine (light_zero hp hd hm p hs μ α β).congr fun ε => ?_
  exact (hex_eq {P with ε} _ _ (zeroed hd) (probeArgs p μ α β)).symm

theorem light_charge (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ) :
    V P.m (diag (output P D loopRows)) 0 := by
  intro p hs _ μ a b _ _
  have h := sand_lim (A:=fun ε => output P D loopRows ε p p μ) (B:=0)
    (light_family hp hd hm p hs μ) a b
  simpa [diag,sand] using h

theorem charge_iff (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ) (c : ℝ) :
    V P.m (gamma139 P D) c ↔ V P.m (gamma133 P D) c := by
  rw [edges]
  have h := (charge P.m).shift (v:=gamma133 P D) (x:=c) (light_charge hp hd hm)
  rwa [sub_zero] at h

def Thin (P : Params) (D : Ct) (d : ℝ × ℝ) (v b : ℝ) :=
  S P.m (sigma46 P D) d ∧ V P.m (gamma133 P D) v ∧ B (pi39 P D) b

theorem direct (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ)
    {u : ℝ × ℝ} {c b : ℝ} : New P D u c b ↔ Thin P D u c b :=
  and_congr_right' (and_congr_left' (charge_iff hp hd hm c))

theorem extension (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ) :
    (∃ E, through P E) ↔ ∃ u c b, Thin P D u c b := by
  simp only [extension_iff hp hd,direct hp hd hm]

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end
