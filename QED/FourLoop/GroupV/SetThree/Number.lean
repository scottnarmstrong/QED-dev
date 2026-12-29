/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetData
public import QED.FourLoop.GroupV.EndBounds
public import QED.FourLoop.GroupV.SetThree.PathFunctions

/-!
# The number of set 3 and its data

The common factor of the target tends to `128 · 256 · 3 · 2 = 196608`. The final integrals have
limits on the mass shell.
-/

open Finset Filter Topology QED.DimReg.GaussCert
open QED.FourLoop.SetThree.Num (toFour toFour_nhds)

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-! ### The target -/

/-- The common factor of the target of set 3. -/
def targetFactor (d : ℝ) : ℝ := 128 * 256 * (d - 1) * (d - 2)

/-- `128 · 256 · 3 · 2 = 196608`. -/
theorem tendsto_targetFactor : Tendsto targetFactor toFour (𝓝 ((196608 : ℚ) : ℝ)) := by
  have h : Continuous targetFactor := by unfold targetFactor; fun_prop
  have h1 := h.tendsto 4
  have h2 : targetFactor 4 = ((196608 : ℚ) : ℝ) := by unfold targetFactor; norm_num
  rw [h2] at h1
  exact h1.mono_left toFour_nhds

/-- **The table of the set is the target.** `X` is the sum over the hosts of the stored
combinations of labels; the factor in front of it is `24 · normFactor · (8 (d - 1) (d - 2))⁻¹`. The
stored target is `16 X`. -/
theorem isTarget_of_table {P X : ℝ → ℂ} {S : SetData} (hS : S.q = targetFactor)
    (h1 : ∀ d, P d = ((24 * normFactor d * (8 * (d - 1) * (d - 2))⁻¹ : ℝ) : ℂ) * X d)
    (h2 : ∀ᶠ d in toFour, 16 * X d = ∑ y ∈ S.K, S.targetCoefficient y d * S.val d y) :
        S.IsTarget P := by
  filter_upwards [h2, QED.FourLoop.SetThree.Num.toFour_dims] with d h3 h4
  have h5 : d - 1 ≠ 0 := by have := h4.1; intro h; linarith
  have h6 : d - 2 ≠ 0 := by have := h4.1; intro h; linarith
  have h7 : targetFactor d * (24 * normFactor d * (8 * (d - 1) * (d - 2))⁻¹) =
      (4 * Real.pi) ^ (4 * (2 - d / 2)) * 16 := by
    unfold targetFactor normFactor
    field_simp
    ring
  rw [← h3, h1, hS, ← mul_assoc, ← Complex.ofReal_mul, h7]
  push_cast
  ring

/-- The number of set 3 with 66 decimals. It is negative. -/
def setThreeNumber : ℚ :=
  -621921063535072522104091223479317643540828610974672004396895089802 / 10 ^ 66

/-- **Set 3.** The remaining arguments are the stored data: the labels `K` with their coefficients,
the final integrals `I` with their coefficients `C`, the functions `num` of the path as numbers in
`fnTab`, and the place `loc` of each final integral among them. -/
noncomputable def setThreeData (K : Finset ℕ) (cn cd : ℕ → List ℤ) (I : Finset ℕ) (C : ℕ → ℚ)
    {n : ℕ}
    (loc : ℕ → Fin n) (num : Fin n → ℕ) : SetData where
  s := 2
  val := Relations.val
  K := K
  num := cn
  den := cd
  q := targetFactor
  N := 196608
  I := I
  C := C
  n := n
  loc := loc
  G t i := fnT (num i) t
  v := setThreeNumber

/-- The number as a decimal. -/
theorem setThreeNumber_eq : ((setThreeNumber : ℚ) : ℝ) =
    -0.621921063535072522104091223479317643540828610974672004396895089802 := by
  rw [setThreeNumber]; norm_num

/-- **The bounds in 50 decimals**, in the form of the other groups. -/
theorem bounds_of_abs_sub_le {A : ℝ}
    (h : |A - (-0.621921063535072522104091223479317643540828610974672004396895089802)| ≤
        1 / 10 ^ 50) :
    -0.62192106353507252210409122347931764354082861097469 < A ∧
      A < -0.62192106353507252210409122347931764354082861097465 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- The final integrals have a value on the mass shell. -/
theorem fnConv_finalFunction : ∀ i ∈ range 123, fnConv (finalFunction i) = true := by decide +kernel

/-- The final integrals have limits on the mass shell. -/
theorem tendsto_finalFunction (i : ℕ) (hi : i ∈ range 123) : ∃ L : ℝ,
    Tendsto (fun d => probAll.packVal 14 d 1 (fnKey (finalFunction i))) toFour (𝓝 (L : ℂ)) :=
  tendsto_shell (finalFunction_lt i hi) (fnConv_finalFunction i hi)

end QED.FourLoop.GroupV.SetThree
