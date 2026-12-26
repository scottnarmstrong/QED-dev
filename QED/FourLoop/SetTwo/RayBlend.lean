/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayBlocks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing direct and Ward estimates on disjoint sets of parents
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

/-- This form retains the auxiliary contacts. Sum all groups before removing them. -/
def WithContact (P : Params) (D : Ct) (J : Finset ℕ) (c : ℝ) := V P.m (diag (v P D J)) c

variable {P : Params} {D : Ct} {J K : Finset ℕ} {d : ℝ × ℝ} {c b : ℝ}

theorem Task.read (hp : 0 < P.m) (hw : Task P D J) (hs : Shell P D J d) :
    WithContact P D J (-(P.e*d.2)) := Criterion.value hw hs hp

theorem WithContact.join (h : WithContact P D J c) (g : WithContact P D K b)
    (hk : Disjoint J K) : WithContact P D (J ∪ K) (c+b) := by
  have he : diag (v P D (J ∪ K)) = diag (v P D J) + diag (v P D K) := by
    funext ε p μ
    ext i j
    simp only [v,diag,output,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
    unfold pick
    rw [split owner _ hk,mul_add]
  rw [WithContact,he]
  exact (charge P.m).add h g

def contactCoeff (P : Params) (D : Ct) (y : ℝ) :=
  x P (OrderNine.flavors P) (cleared D 2)*y

theorem remove (hd : lower P D) {y : ℝ} (hy : V P.m (gamma2 P (ordinary P.e (cleared D 2))) y) :
    WithContact P D parents c ↔ Direct P D parents (c - contactCoeff P D y) := by
  rw [WithContact,Direct,only_edges,all_marks _ _ hd]
  exact (charge P.m).shift ((charge P.m).scale _ hy)

theorem full (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ) :
    New P D d c b ↔ Shell P D parents d ∧ Direct P D parents c ∧ Null P D lightInputs b := by
  rw [direct hp hd hm,Shell,Direct,Null,self46,photon39,only_edges]
  rfl

/-- All direct readings, or a shell reading and the Ward test over any subset
combined with direct charge estimates over its complement. -/
theorem complete (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ)
    (hs : Shell P D parents d) (hb : Null P D lightInputs b) (h : WithContact P D parents c)
    {y : ℝ} (hy : V P.m (gamma2 P (ordinary P.e (cleared D 2))) y) :
    New P D d (c-contactCoeff P D y) b :=
  (full hp hd hm).mpr ⟨hs,(remove hd hy).mp h,hb⟩

def Work (P : Params) (D : Ct) :=
  (∃ d, Shell P D parents d) ∧ (∃ b, Null P D lightInputs b) ∧
    ((∃ c, Direct P D parents c) ∨ (∃ c, WithContact P D parents c) ∨ Task P D parents)

theorem work_iff (hp : Regulated P) (hd : lower P D) (hm : P.mγ ≤ P.Λ) :
    (∃ E, through P E) ↔ Work P D := by
  rw [extension_iff hp hd]
  constructor
  · rintro ⟨d,c,b,h⟩
    obtain ⟨hs,hc,hb⟩ := (full hp hd hm).mp h
    exact ⟨⟨_,hs⟩,⟨_,hb⟩,.inl ⟨_,hc⟩⟩
  rintro ⟨⟨d,hs⟩,⟨b,hb⟩,hv⟩
  rcases hv with ⟨c,hc⟩|hv
  · exact ⟨_,_,_,(full hp hd hm).mpr ⟨hs,hc,hb⟩⟩
  have ht : ∃ c, WithContact P D parents c := hv.elim id (fun hw => ⟨_,hw.read hp.hm hs⟩)
  obtain ⟨c,hc⟩ := ht
  obtain ⟨y,hy⟩ := two_charge hp (ordinary P.e (cleared D 2))
  exact ⟨_,_,_,complete hp hd hm hs hb hc hy⟩

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end
