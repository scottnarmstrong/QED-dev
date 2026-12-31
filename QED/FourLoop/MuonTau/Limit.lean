module

public import QED.FourLoop.MuonTau.PhotonMixed
public import QED.FourLoop.MuonTau.Integrable
import Mathlib.Tactic.Ring

/-! Composition of the regulator windows and the transfer window. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton)

variable {n : ℕ}

/-- Remove the fermion regulators after the spectral identification. -/
theorem FermionLimit.close {G : Family} (h : FermionLimit G)
    (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hh : ∀ i, P₀.m < mH i) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ (P : Params) (H : Fin n → HeavyLepton), P.e = P₀.e → P.m = P₀.m →
      (∀ i, (H i).m = mH i) → Fermions P H → Above R P H →
      |G.dispersion P H - G.whole (fun i => P₀.m / mH i)| < η := by
  obtain ⟨R, hR⟩ := h P₀ mH he hm hh η hη
  refine ⟨R, fun P H e m masses hf ha => ?_⟩
  obtain ⟨hi, ht⟩ := hR P H e m masses hf ha
  have hj := G.integrable (fun i => P₀.m / mH i) fun i => by
    rw [abs_of_pos (div_pos hm (hm.trans (hh i)))]
    exact (div_le_one (hm.trans (hh i))).mpr (hh i).le
  rw [G.dispersion_eq, G.whole_eq, ← intervalIntegral.integral_sub hi hj]
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans_lt ht

/-- First choose one common lower bound for every fermion mass. Once the
blocks are fixed, choose both photon windows together. The final transfer
window may depend on the counterterms, including their level-two share. -/
theorem Inputs.group (h : Inputs) (G : Family) (P₀ : Params) (mH : Fin n → ℝ)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hh : ∀ i, P₀.m < mH i) :
    IsGroupLimit G P₀ mH (G.whole (fun i => P₀.m / mH i)) := by
  intro η hη
  obtain ⟨R, hR⟩ := FermionLimit.close (decouple G) P₀ mH he hm hh (half_pos hη)
  refine ⟨R, ?_⟩
  intro M₁ M₂ c₁ c₂ hm₁ hm₂ hr₁ hr₂ hc hd MH₁ MH₂ cH₁ cH₂ hh₁ hh₂ hs₁ hs₂ hu hv
  let X := { P₀ with M₁, M₂, c₁, c₂ }
  let H : Fin n → HeavyLepton := fun i => ⟨mH i, MH₁ i, MH₂ i, cH₁ i, cH₂ i⟩
  have hf : Fermions X H :=
    ⟨he, hm, hh, ⟨hm₁, hm₂, hc, hd⟩, fun i => ⟨hh₁ i, hh₂ i, hu i, hv i⟩⟩
  have hM := hR X H rfl rfl (fun _ => rfl) hf ⟨hr₁, hr₂, hs₁, hs₂⟩
  have hq := half_pos (half_pos hη)
  obtain ⟨δ, hδ, L, hL⟩ := h.photons.limit G hf _ hq
  refine ⟨min δ (2 * P₀.m), lt_min hδ (mul_pos zero_lt_two hm), max L δ, ?_⟩
  intro a b ha _ ha' hb' P hP
  subst P
  let Y := { X with mγ := a, Λ := b }
  have hp : Physical Y H :=
    ⟨⟨he, hm, hh, hf.electron, hf.pairs⟩, ha,
      (lt_min_iff.mp ha').1.trans (max_lt_iff.mp hb').2, (lt_min_iff.mp ha').2⟩
  have hg := hL a b ha (lt_min_iff.mp ha').1 (max_lt_iff.mp hb').1
  have hn : ‖(G.fixed Y H : ℂ) - (G.whole (fun i => P₀.m / mH i) : ℂ)‖ <
      η / 2 / 2 + η / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub_le _ (G.dispersion X H) _).trans_lt (add_lt_add hg hM)
  refine ⟨hp.exists_lower, fun D hD => ?_⟩
  have ht := Family.test_move (h.transfer G hp (D := D) hD hq) hn
  rw [show η / 2 / 2 + (η / 2 / 2 + η / 2) = η by ring] at ht
  have hs := h.share G hp (D := D) hD
  cases G with
  | Ia | Ib => exact ht
  | IIa | IIc =>
    refine ⟨⟨_, (hs _).mpr rfl⟩, fun s hss => ?_⟩
    rw [(hs s).mp hss]
    exact ht

theorem Inputs.groupIa (h : Inputs) (P₀ : Params) (mH : Fin n → ℝ)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hh : ∀ i, P₀.m < mH i) :
    IsGroupLimit .Ia P₀ mH (integralIa (fun i => P₀.m / mH i)) :=
  h.group .Ia P₀ mH he hm hh

theorem Inputs.groupIb (h : Inputs) (P₀ : Params) (mH : Fin n → ℝ)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hh : ∀ i, P₀.m < mH i) :
    IsGroupLimit .Ib P₀ mH (integralIb (fun i => P₀.m / mH i)) :=
  h.group .Ib P₀ mH he hm hh

theorem Inputs.groupIIa (h : Inputs) (P₀ : Params) (mH : Fin n → ℝ)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hh : ∀ i, P₀.m < mH i) :
    IsGroupLimit .IIa P₀ mH (integralIIa (fun i => P₀.m / mH i)) :=
  h.group .IIa P₀ mH he hm hh

theorem Inputs.groupIIc (h : Inputs) (P₀ : Params) (mH : Fin n → ℝ)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hh : ∀ i, P₀.m < mH i) :
    IsGroupLimit .IIc P₀ mH (integralIIc (fun i => P₀.m / mH i)) :=
  h.group .IIc P₀ mH he hm hh

end QED.FourLoop.MuonTau

end
