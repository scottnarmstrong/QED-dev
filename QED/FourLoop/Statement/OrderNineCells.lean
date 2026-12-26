/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineGrid

/-!
# A necessary and sufficient residual test with finite rational data on the open line
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration Real
namespace QED.OrderNine
noncomputable section


open OpenCatalogue OpenCatalogue.Routing
open QFT.PowerSimplex QFT.PowerSimplex.Adaptive
open MeasureTheory

variable {Y : Amplitude} {x y : ℂ} {a b A r : ℝ} {P : Params} {D : Ct}

theorem At.recenter (h : At Y x a P D) (he : a + ‖x-y‖ ≤ b) : At Y y b P D := by
  obtain ⟨Q,hQ,h⟩ := h
  refine ⟨Q,hQ,fun p' p hp => ?_⟩
  obtain ⟨V,F,hv,hf,hh⟩ := h p' p hp
  exact ⟨V,F,hv,hf,(norm_sub_le_norm_sub_add_norm_sub _ x _).trans_lt
    ((add_lt_add_left hh _).trans_le he)⟩

/-- For each actual cutoff pair the tree error is charged to the remaining budget.
The tree and the level-three counterterms may depend on the cutoffs. -/
def Boxed (B r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, lower X D ∧ ∃ s a c b, Sources X D s a c b ∧
      let E := canonical X D s a c b
      ∃ T : Cells, T.Valid X E ∧ (T.result.r:ℝ) < η / 4 ∧
        At otherSector ((B:ℂ) - T.result.center) (η+r-(T.result.r:ℝ)) X E

theorem boxed_iff : Boxed A r ↔ Offset A r := by
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (regulated he hm) (h P he hm η hη)
    rintro X _ _ hx ⟨D,hd,s,a,c,b,hs,T,ht,_,hq⟩
    refine ⟨D,hd,s,a,c,b,hs,hq.recenter ?_⟩
    rw [sub_sub_sub_cancel_left]
    have hh := Cells.sound hx _ ht
    unfold Disc.Covers at hh
    linarith
  · intro h P he hm η hη
    apply Cutoffs.zip (regulated he hm) (h P he hm _ (half_pos hη))
    rintro X _ _ hx ⟨D,hd,s,a,c,b,hs,hq⟩
    obtain ⟨T,ht,hv,hr⟩ := Cells.finite_certificate hx (canonical X D s a c b)
      (show 0 < η/4 by positivity)
    refine ⟨D,hd,s,a,c,b,hs,T,ht,hr,hq.recenter ?_⟩
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    unfold Disc.Covers at hv
    linarith

theorem window_iff_boxed : Window A r ↔ Boxed (A-knownValue) r := by
  rw [boxed_iff,window_iff_offset]

theorem target_iff_boxed : Target A ↔ Boxed (A-knownValue) 0 := window_iff_boxed

theorem boxed_pass (ex : ∀ ε : ℝ, 0 < ε → ∃ a : ℚ, Boxed a ε)
    (h : Boxed (-1.9284479) 0.00000049) :
    Enclosed (-1.91224625) (-1.91224525) 0.000001 := by
  apply joined_pass _ (joined_iff.mpr (boxed_iff.mp h))
  intro ε he
  obtain ⟨a,ha⟩ := ex ε he
  exact ⟨a,joined_iff.mpr (boxed_iff.mp ha)⟩

end
end QED.OrderNine
end
