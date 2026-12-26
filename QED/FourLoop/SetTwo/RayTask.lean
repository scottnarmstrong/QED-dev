/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayTest
public import QED.FourLoop.SetTwo.RayThin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Ward task only on the 46 surviving parents with open marks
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

def Task (P : Params) (D : Ct) (J : Finset ℕ) :=
  Criterion P.e P.m (s P D J) (v P D J)

variable {P : Params} {D : Ct} {J K : Finset ℕ}

theorem split {α : Type} (f : α → ℕ) (g : α → ℂ) (h : Disjoint J K) (l : List α) :
    ((l.filter fun r => decide (f r ∈ J ∪ K)).map g).sum =
      ((l.filter fun r => decide (f r ∈ J)).map g).sum +
      ((l.filter fun r => decide (f r ∈ K)).map g).sum := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    by_cases hx : f r ∈ J
    · have hy := Finset.disjoint_left.mp h hx
      simp [hx,hy,add_assoc] at ih ⊢
      exact ih
    · by_cases hy : f r ∈ K <;> simp [hx,hy,add_left_comm] at ih ⊢ <;>
        simpa only [add_assoc,add_left_comm] using ih

theorem Task.join (a : Task P D J) (b : Task P D K) (h : Disjoint J K) : Task P D (J ∪ K) := by
  have hs : s P D (J ∪ K) = s P D J + s P D K := by
    funext ε p
    ext i j
    simp only [s,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
    rw [split (fun r : Sr => r.2.serial) _ h,mul_add]
  have hv : v P D (J ∪ K) = v P D J + v P D K := by
    funext ε p' p μ
    ext i j
    simp only [v,output,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
    unfold pick
    rw [split owner _ h,mul_add]
  rw [Task,hs,hv]
  exact Criterion.add a b

/-- The slope of the 46 parents fixes the *sum including the 11 contacts*.
Removing those from the direct vertex problem costs one known two-loop reading. -/
theorem predicted (hp : Regulated P) (hd : lower P D) (hw : Task P D parents)
    {d : ℝ × ℝ} {c : ℝ} (hs : S P.m (sigma46 P D) d)
    (hc : V P.m (gamma2 P (ordinary P.e (cleared D 2))) c) :
    V P.m (gamma133 P D) (-(P.e*d.2) - x P (OrderNine.flavors P) (cleared D 2)*c) := by
  have hx := Criterion.value hw (by rwa [self46] : S P.m (s P D parents) d) hp.hm
  rw [all_marks _ _ hd] at hx
  exact ((charge P.m).shift ((charge P.m).scale _ hc)).mp hx

theorem ward (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ) (hw : Task P D parents) :
    (∃ E, through P E) ↔ ∃ u b, S P.m (sigma46 P D) u ∧ B (pi39 P D) b := by
  rw [extension hp hd hm]
  constructor
  · rintro ⟨u,c,b,hs,_,hb⟩
    exact ⟨u,b,hs,hb⟩
  · rintro ⟨u,b,hs,hb⟩
    obtain ⟨c,hc⟩ := two_charge hp (ordinary P.e (cleared D 2))
    exact ⟨u,_,b,hs,predicted hp hd hw hs hc,hb⟩

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end
