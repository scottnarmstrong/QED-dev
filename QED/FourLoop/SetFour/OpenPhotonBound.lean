/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonPlacesLarge
public import QED.FourLoop.SetFour.OpenPhotonHalves
public import QED.FourLoop.SetFour.OpenSelfLarge
public import QED.FourLoop.SetFour.OpenMeasurable

/-!
# Group IV(c): the bound of the radiative correction of the open line

* `radLine_split`: the photon around all three vertices with the charge counterterm, the two
  self-energies with the mass shift, and the five other places;
* `radLine_large`: the bound for `s ≥ 1`;
* `radLine_bound_of`: the bound of the integral over `s` from the bound for `s ≤ 1`.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl (electronDen electronLine)
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.OpenPhoton

/-- The places of the inner photon without infrared cancellation. -/
def otherPlaces : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)}

theorem radLine_split (s : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    radLine s k₁ k₃ a u ρ =
      (chordLine s (0, 3) k₁ k₃ a u ρ + waveOne s * electronLine 1 k₁ k₃ a u ρ) +
        (chordLine s (1, 1) k₁ k₃ a u ρ + chordLine s (2, 2) k₁ k₃ a u ρ -
          massOne s * massLine k₁ k₃ a u ρ) +
        ∑ c ∈ otherPlaces, chordLine s c k₁ k₃ a u ρ := by
  have h : chords = insert (0, 3) (insert (1, 1) (insert (2, 2) otherPlaces)) := by decide
  rw [radLine, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide)]
  ring

/-- The bound of a part of the open line for `s ≥ 1`. -/
def LargeBound (f : ℝ → E4 → E4 → (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ) : Prop :=
  ∃ C : ℝ, ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ a u ρ, ∀ s : ℝ, 1 ≤ s →
    ‖f s k₁ k₃ a u ρ‖ ≤ C * lineSize k₁ k₃ *
      (min 1 ‖electronDen 1 k₁‖ * min 1 ‖electronDen 1 k₃‖) ^ (-(1 / 8) : ℝ) *
        s ^ (-(17 / 16) : ℝ)

theorem LargeBound.add {f g : ℝ → E4 → E4 → (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ}
    (hf : LargeBound f) (hg : LargeBound g) :
    LargeBound fun s k₁ k₃ a u ρ => f s k₁ k₃ a u ρ + g s k₁ k₃ a u ρ := by
  obtain ⟨C, h⟩ := hf
  obtain ⟨C', h'⟩ := hg
  refine ⟨C + C', fun k₁ k₃ h₁ h₃ a u ρ s hs => (norm_add_le _ _).trans
    ((add_le_add (h k₁ k₃ h₁ h₃ a u ρ s hs) (h' k₁ k₃ h₁ h₃ a u ρ s hs)).trans (le_of_eq ?_))⟩
  ring

theorem LargeBound.sum {ι : Type*} (S : Finset ι)
    {f : ι → ℝ → E4 → E4 → (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ}
    (hf : ∀ i ∈ S, LargeBound (f i)) :
    LargeBound fun s k₁ k₃ a u ρ => ∑ i ∈ S, f i s k₁ k₃ a u ρ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (S.mem_insert_self i)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **The open line for `s ≥ 1`** from the five places without infrared cancellation. -/
theorem radLine_large_of (h : ∀ c ∈ otherPlaces, LargeBound fun s => chordLine s c) :
    LargeBound radLine := by
  obtain ⟨C, -, h₁⟩ := around_large
  have h₁' : LargeBound fun s k₁ k₃ a u ρ =>
    chordLine s (0, 3) k₁ k₃ a u ρ + waveOne s * electronLine 1 k₁ k₃ a u ρ := ⟨C, h₁⟩
  have h₂ : LargeBound fun s k₁ k₃ a u ρ => chordLine s (1, 1) k₁ k₃ a u ρ +
    chordLine s (2, 2) k₁ k₃ a u ρ - massOne s * massLine k₁ k₃ a u ρ := selfEnergy_large
  obtain ⟨C', h'⟩ := (h₁'.add h₂).add (LargeBound.sum otherPlaces h)
  exact ⟨C', fun k₁ k₃ hk₁ hk₃ a u ρ s hs => by
    rw [radLine_split]; exact h' k₁ k₃ hk₁ hk₃ a u ρ s hs⟩

/-- **The open line for `s ≥ 1`.** -/
theorem radLine_large : LargeBound radLine := by
  obtain ⟨C, -, h⟩ := places_large
  exact radLine_large_of fun c hc => ⟨C, h c hc⟩

/-- **The uniform bound of the radiative correction**, from its bound for `s ≤ 1`.
The right side is `lineSize` times `lineLoss (1/8)`. -/
theorem radLine_bound_of
    (hs : ∃ C : ℝ, ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ a u ρ, ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖radLine s k₁ k₃ a u ρ‖ ≤ C * lineSize k₁ k₃ * min (1 / s) ((1 + ‖k₁‖ + ‖k₃‖) / √s)) :
    ∃ C : ℝ, ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ a u ρ,
      IntegrableOn (fun s => radLine s k₁ k₃ a u ρ) (Ioi 0) ∧
        ∫ s in Ioi 0, ‖radLine s k₁ k₃ a u ρ‖ ≤ C * lineSize k₁ k₃ *
          (((1 + ‖k₁‖) * (1 + ‖k₃‖)) ^ (1 / 8 : ℝ) *
            (min 1 ‖electronDen 1 k₁‖ * min 1 ‖electronDen 1 k₃‖) ^ (-(1 / 8) : ℝ)) := by
  obtain ⟨C, h₁⟩ := hs
  obtain ⟨C', h₂⟩ := radLine_large
  refine ⟨16 * (|C| + |C'|), fun k₁ k₃ hk₁ hk₃ a u ρ => ?_⟩
  have L : 0 ≤ lineSize k₁ k₃ := by unfold lineSize; positivity
  obtain ⟨w1, -, -⟩ := soft_rpow_le hk₁ hk₃
  simp only [soft] at w1
  set W := (min 1 ‖electronDen 1 k₁‖ * min 1 ‖electronDen 1 k₃‖) ^ (-(1 / 8) : ℝ)
  have n1 := norm_nonneg k₁
  have n3 := norm_nonneg k₃
  have hB : 0 < 1 + ‖k₁‖ + ‖k₃‖ := by positivity
  set N := ((1 + ‖k₁‖) * (1 + ‖k₃‖)) ^ (1 / 8 : ℝ) with hN
  have N1 : 1 ≤ N := Real.one_le_rpow (by nlinarith [mul_nonneg n1 n3]) (by norm_num)
  have BN : (1 + ‖k₁‖ + ‖k₃‖) ^ (1 / 8 : ℝ) ≤ N :=
    Real.rpow_le_rpow hB.le (by nlinarith [mul_nonneg n1 n3]) (by norm_num)
  obtain ⟨i, b⟩ := integral_halves (f := fun s => radLine s k₁ k₃ a u ρ)
    (radLine_slice_measurable k₁ k₃ a u ρ) (A := |C| * lineSize k₁ k₃)
    (A' := |C'| * lineSize k₁ k₃ * W) (by positivity) hB
    (fun s hs => (h₁ k₁ k₃ hk₁ hk₃ a u ρ s hs).trans (by
      have := hs.1
      gcongr
      exact le_abs_self C))
    (fun s hs => (h₂ k₁ k₃ hk₁ hk₃ a u ρ s hs).trans (by
      have : 0 < s := by linarith
      gcongr
      exact le_abs_self C'))
  refine ⟨i, b.trans ?_⟩
  have x1 : |C| * lineSize k₁ k₃ * (1 + ‖k₁‖ + ‖k₃‖) ^ (1 / 8 : ℝ) ≤
      |C| * lineSize k₁ k₃ * (N * W) := by
    refine mul_le_mul_of_nonneg_left (BN.trans ?_) (by positivity)
    exact le_mul_of_one_le_right (by linarith) w1
  have x2 : |C'| * lineSize k₁ k₃ * W ≤ |C'| * lineSize k₁ k₃ * (N * W) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) N1) (by positivity)
  linarith

end QED.FourLoop.OpenPhoton

end
