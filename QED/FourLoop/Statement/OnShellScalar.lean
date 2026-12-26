/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.OriginProof
public import QED.FourLoop.Statement.OrderNineCells
import Mathlib.Tactic.Linarith

/-!
# Preserve the error radius in the reduction to a scalar evaluated at fixed cutoffs
-/

@[expose] public section
open QED.WickModel Complex
namespace QED.OrderNine
noncomputable section

variable {Y : Amplitude} {P : Params} {D : Ct} {A B a b r : ℝ}

theorem CloseAt.meet (hp : Regulated P) (h : CloseAt Y A a P D) (k : CloseAt Y B b P D) :
    |A - B| < a + b := by
  obtain ⟨Q,hQ,hq⟩ := h
  obtain ⟨R,hR,hr⟩ := k
  obtain ⟨u,v,hu,hv⟩ := pair hp.hm hQ hR
  obtain ⟨V,F,hV,hF,hA⟩ := hq u v hu
  have ht := (hr u v hv).tested (G:=fun z => ‖z - (B:ℂ)‖ < b) hp.he hp.hm hv (fun _ g => g)
  have hB := (ht.2 V hV).2 F hF
  rw [norm_sub_rev] at hA
  have hg := (norm_sub_le_norm_sub_add_norm_sub (A:ℂ) (observable P F) B).trans_lt
    (add_lt_add hA hB)
  rwa [←ofReal_sub,norm_real,Real.norm_eq_abs] at hg

def ScalarBand (f : Params → ℝ) (A r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => |f X - A| < η + r

def Evaluates (Y : Amplitude) (f : Params → ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m →
    Cutoffs P fun X => Regulated X ∧ ∀ D, through X D →
      ∀ η : ℝ, 0 < η → At Y (f X) η X D

theorem Evaluates.band {f : Params → ℝ} (hf : Evaluates Y f) :
    Band Y A r ↔ ScalarBand f A r := by
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (hf _ he hm) (h P he hm _ (half_pos hη))
    intro X _ _ hx h
    obtain ⟨D,hd⟩ := PowerCounting.Origin.exists_through hx.1
    have hi := CloseAt.meet hx.1 (close_iff.mpr (hx.2 D hd _ (half_pos hη))) (h D hd)
    rwa [← add_assoc,add_halves] at hi
  · intro h P he hm η hη
    apply Cutoffs.zip (hf _ he hm) (h P he hm _ (half_pos hη))
    intro X _ _ hx h D hd
    apply close_iff.mpr
    refine (hx.2 D hd _ (half_pos hη)).recenter ?_
    rw [←ofReal_sub,norm_real,Real.norm_eq_abs]
    linarith only [h]

theorem Evaluates.block {f : Params → ℝ} (hf : Evaluates Y f) :
    Block Y A ↔ ScalarBand f A 0 := Band.exact_iff.symm.trans hf.band

end
end QED.OrderNine
end
