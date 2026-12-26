/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineReduced
public import QED.FourLoop.Statement.WardCharge
import Mathlib.Tactic.FieldSimp

/-!
# One route to the remaining analytic problem

A sufficient Ward identity replaces the independent charge datum.
The self-energy data and the photon coefficient still have to be proved.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Numerical.Level
open QED.Graded QED.ChainPilot QED.GradedProof.X2
namespace QED.OrderNine
noncomputable section

open Ward QFT

variable {P : Params} {D E : Ct} {s a c b : ℝ}

def WardInputs (P : Params) (D : Ct) (s a b : ℝ) : Prop :=
  SelfData P (flavors P) (cleared D 2) 3 electron s a ∧
  PhotonData P (flavors P) (cleared D 2) 3 b ∧
  Ray P (flavors P) (cleared D 2) 3 electron

theorem WardInputs.sources (h : WardInputs P D s a b) (hm : 0 < P.m) :
    Sources P D s a (-(P.e*a)) b :=
  ⟨h.1,h.2.2.charge h.1 hm,h.2.1⟩

theorem Sources.identified (h : Sources P D s a c b) (hp : Regulated P)
    (hd : lower P D) (he : through P E) :
    atLevel E 2 = coeffs P s a c b := by
  have hh := hp.agree hd he.lower
  exact (h.solve hp hd _).mp
    ((ChainProof.SetANestedAt.isRenormalizedThrough_congr (replace_read hh) P _ _).mpr he)

theorem WardInputs.renormalized (h : WardInputs P D s a b) (hp : Regulated P) (hd : lower P D) :
    (∃ E, through P E) ∧
    ∀ E, through P E →
      (∀ f, E.d₁ f 2 = E.d₂ f 2 ∧ E.d₂ f 2 = a/P.e^6 ∧
       E.dm f 2 = (s+a*P.m)/(P.e^6*P.m)) ∧ E.d₃ 2 = -b/P.e^6 := by
  have hh := h.sources hp.hm
  refine ⟨⟨_,hh.renorm hp hd⟩,fun E he => ?_⟩
  have hc := hh.identified hp hd he
  refine ⟨fun f => ?_,congrArg Prod.snd hc⟩
  have hf := congrFun (congrArg Prod.fst hc) f
  have h1 : E.d₁ f 2 = -(-(P.e*a))/P.e^7 := congrArg Prod.fst hf
  have h2 : E.d₂ f 2 = a / P.e^6 := congrArg (fun x => x.2.1) hf
  refine ⟨?_,h2,congrArg (fun x => x.2.2) hf⟩
  rw [h1,h2,neg_neg]
  have hne := hp.he
  field_simp

/-- Sufficient, without requiring the final argument to provide a separate
charge coefficient. The diagrams in rest can be combined before taking
any of the limits. -/
def WardPlan (B r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, lower X D ∧ ∃ s a b, WardInputs X D s a b ∧
      ∃ Q > 0, ∀ p' p, shell X.m Q p' p →
        Estimate rest B (η+r) X (canonical X D s a (-(X.e*a)) b) p' p

theorem WardPlan.reduced {B r : ℝ} (h : WardPlan B r) : Reduced B r := by
  intro P he hm η hη
  have hh := h P he hm η hη
  apply Cutoffs.zip hh hh
  rintro X _ hX ⟨D,hd,s,a,b,hu,hq⟩ _
  exact ⟨D,hd,s,a,_,b,hu.sources (hX.symm ▸ hm),hq⟩

theorem WardPlan.window {B r : ℝ} (h : WardPlan B r) : Window (B + moment 3) r :=
  window_iff_reduced.mpr (by simpa using h.reduced)

theorem WardPlan.release {B : ℝ} {b out : Ball} {width : ℚ}
    (h : WardPlan B 0) (hb : b.Covers B)
    (cost : (plusIA b).accepts out = true) (tight : 2 * out.rad ≤ width) :
    Enclosed (out.mid-out.rad) (out.mid+out.rad) width :=
  release_reduced h.reduced hb cost tight

end
end QED.OrderNine
end
