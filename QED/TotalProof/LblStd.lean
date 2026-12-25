/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertStatements
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The loop functions with a single denominator

`loopStdForm : LoopStdForm`. With `A = denA w p q x y`, `B = denB p q x y`, `z = 1 - x - y` one has
`A - B = (w - p - q) x y`. The products with both denominators reduce to `A` alone by three exact
`x`-derivatives (`std_one`, `std_two`, `std_three`): the antiderivatives vanish at `x = 0` and are
odd under `y ↦ 1 - y` on the side `x = 1 - y`. The case `w = p + q` has its own antiderivatives.
After that a permutation of the corners of the triangle brings `A` to `denA s₃ s₁ s₂`.
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### The closed triangle -/

private def ctri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private theorem isCompact_ctri : IsCompact ctri := by
  refine (isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    exact ⟨⟨h1, h2⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

private theorem integrable_of_cont {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f ctri) :
    IntegrableOn f tri :=
  (hf.integrableOn_compact isCompact_ctri).mono_set fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

section Den

variable {w p q : ℝ} (hw : 0 < w) (hp : 0 < p) (hq : 0 < q)

include hw hp hq in
private theorem denA_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    0 < denA w p q x y := by
  have hz : 0 ≤ 1 - x - y := by linarith
  unfold denA; positivity

include hp hq in
private theorem denB_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    0 < denB p q x y := by
  have hx' : 0 ≤ 1 - x := by linarith
  have hy' : 0 ≤ 1 - y := by linarith
  unfold denB; positivity

private theorem cont_denA (w p q : ℝ) : Continuous fun z : ℝ × ℝ => denA w p q z.1 z.2 := by
  unfold denA; fun_prop

private theorem cont_denB (p q : ℝ) : Continuous fun z : ℝ × ℝ => denB p q z.1 z.2 := by
  unfold denB; fun_prop

include hw hp hq in
private theorem int_overA {N : ℝ × ℝ → ℝ} (hN : Continuous N) (n : ℕ) :
    IntegrableOn (fun z => N z / denA w p q z.1 z.2 ^ n) tri :=
  integrable_of_cont (hN.continuousOn.div ((cont_denA w p q).pow n).continuousOn fun _ hz =>
    pow_ne_zero n (denA_pos hw hp hq hz.1 hz.2.1 hz.2.2).ne')

include hw hp hq in
private theorem int_overAB {N : ℝ × ℝ → ℝ} (hN : Continuous N) (n m : ℕ) :
    IntegrableOn (fun z => N z / (denA w p q z.1 z.2 ^ n * denB p q z.1 z.2 ^ m)) tri :=
  integrable_of_cont (hN.continuousOn.div
    (((cont_denA w p q).pow n).mul ((cont_denB p q).pow m)).continuousOn fun _ hz =>
      mul_ne_zero (pow_ne_zero n (denA_pos hw hp hq hz.1 hz.2.1 hz.2.2).ne')
        (pow_ne_zero m (denB_pos hp hq hz.1 hz.2.1 hz.2.2).ne'))

/-- Integrable on the triangle with integral zero. -/
private def HZ (E : ℝ × ℝ → ℝ) : Prop := IntegrableOn E tri ∧ ∫ z in tri, E z = 0

private theorem HZ.zero : HZ fun _ => 0 := ⟨integrableOn_zero, by simp⟩

private theorem HZ.mul {E : ℝ × ℝ → ℝ} (h : HZ E) (c : ℝ) : HZ fun z => c * E z :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2, mul_zero]⟩

private theorem HZ.add {E F : ℝ × ℝ → ℝ} (h : HZ E) (h' : HZ F) : HZ fun z => E z + F z :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2, add_zero]⟩

private theorem HZ.congr {E F : ℝ × ℝ → ℝ} (h : HZ E) (he : ∀ z, F z = E z) : HZ F := by
  rw [funext he]; exact h

private theorem HZ.swap {E : ℝ × ℝ → ℝ} (h : HZ E) : HZ fun z => E z.swap :=
  ⟨integrableOn_tri_swap h.1, by rw [setIntegral_tri_swap, h.2]⟩

/-! ### Exact derivatives -/

/-- An `x`-derivative whose primitive vanishes at `x = 0` and is odd on the side `x = 1 - y`. -/
private theorem integral_exact {V V' : ℝ → ℝ → ℝ}
    (hd : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → HasDerivAt (fun x => V x y) (V' x y) x)
    (hi : IntegrableOn (fun z : ℝ × ℝ => V' z.1 z.2) tri)
    (h0 : ∀ y, V 0 y = 0) (ho : ∀ y, V y (1 - y) = -V (1 - y) y) :
    HZ fun z => V' z.1 z.2 := by
  refine ⟨hi, ?_⟩
  rw [setIntegral_tri_dx (V := V) (fun y hy x hx => (hd x y hx.1 hy.1.le
      (by linarith [hx.2])).continuousAt.continuousWithinAt)
    (fun y hy x hx => hd x y hx.1.le hy.1.le (by linarith [hx.2])) hi]
  simp only [h0, sub_zero]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun y => V (1 - y) y) (1 : ℝ)
  simp only [sub_self, sub_zero, sub_sub_cancel, ho, intervalIntegral.integral_neg] at h
  linarith

private theorem deriv_denA (w p q x y : ℝ) : HasDerivAt (fun x => denA w p q x y)
    (w * y + p * (1 - 2 * x - y) - q * y) x := by
  have hz : HasDerivAt (fun x : ℝ => 1 - x - y) (-1) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).sub_const y
  have h := ((((hasDerivAt_id x).mul_const y).const_mul w).const_add 1).add
    (((hasDerivAt_id x).mul hz).const_mul p) |>.add ((hz.const_mul y).const_mul q)
  exact h.congr_deriv (by simp only [id]; ring)

private theorem deriv_denB (p q x y : ℝ) : HasDerivAt (fun x => denB p q x y)
    (p * (1 - 2 * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h := ((((hasDerivAt_id x).mul h1).const_mul p).const_add 1).add_const (q * (y * (1 - y)))
  exact h.congr_deriv (by simp only [id]; ring)

private theorem deriv_xy (c x y : ℝ) : HasDerivAt (fun x => c * (x * y)) (c * y) x := by
  simpa using ((hasDerivAt_id x).mul_const y).const_mul c

private theorem den_left (w p q y : ℝ) : denA w p q 0 y = denB p q 0 y := by
  unfold denA denB; ring

private theorem denA_flip (w p q y : ℝ) : denA w p q y (1 - y) = denA w p q (1 - y) y := by
  unfold denA; ring

private theorem denB_flip (p q y : ℝ) : denB p q y (1 - y) = denB p q (1 - y) y := by
  unfold denB; ring

/-- The logarithm of the ratio of the denominators. -/
private noncomputable def ell (w p q x y : ℝ) : ℝ :=
  Real.log (denB p q x y) - Real.log (denA w p q x y)

private theorem ell_left (w p q y : ℝ) : ell w p q 0 y = 0 := by
  unfold ell; rw [den_left, sub_self]

private theorem ell_flip (w p q y : ℝ) : ell w p q y (1 - y) = ell w p q (1 - y) y := by
  unfold ell; rw [denA_flip, denB_flip]

include hw hp hq in
/-- First reduction: `p x y (1 - 2x)(1 - 2y) / (A B)` against `y (1 - 2y) / A`. -/
private theorem std_one :
    HZ fun z : ℝ × ℝ => p * z.1 * z.2 * (1 - 2 * z.1) * (1 - 2 * z.2) /
        (denA w p q z.1 z.2 ^ 1 * denB p q z.1 z.2 ^ 1) -
      z.2 * (1 - 2 * z.2) / denA w p q z.1 z.2 ^ 1 := by
  have hi : IntegrableOn (fun z : ℝ × ℝ => p * z.1 * z.2 * (1 - 2 * z.1) * (1 - 2 * z.2) /
        (denA w p q z.1 z.2 ^ 1 * denB p q z.1 z.2 ^ 1) -
      z.2 * (1 - 2 * z.2) / denA w p q z.1 z.2 ^ 1) tri :=
    (int_overAB hw hp hq (by fun_prop) 1 1).sub (int_overA hw hp hq (by fun_prop) 1)
  by_cases hδ : w - p - q = 0
  · refine integral_exact (V := fun x y => -(1 - 2 * y) * (x * y) / denA w p q x y)
      (V' := fun x y => p * x * y * (1 - 2 * x) * (1 - 2 * y) /
        (denA w p q x y ^ 1 * denB p q x y ^ 1) - y * (1 - 2 * y) / denA w p q x y ^ 1)
      (fun x y hx hy hxy => ?_) hi (fun y => by simp) fun y => by rw [denA_flip]; ring
    have hA := (denA_pos hw hp hq hx hy hxy).ne'
    have hB : denB p q x y = denA w p q x y := by
      obtain rfl : w = p + q := by linarith
      unfold denA denB; ring
    refine ((deriv_xy _ x y).div (deriv_denA w p q x y) hA).congr_deriv ?_
    rw [hB]
    obtain rfl : w = p + q := by linarith
    field_simp
    simp only [denA]
    ring
  · refine integral_exact (V := fun x y => (1 - 2 * y) / (w - p - q) * ell w p q x y)
      (V' := fun x y => p * x * y * (1 - 2 * x) * (1 - 2 * y) /
        (denA w p q x y ^ 1 * denB p q x y ^ 1) - y * (1 - 2 * y) / denA w p q x y ^ 1)
      (fun x y hx hy hxy => ?_) hi (fun y => by simp only [ell_left, mul_zero])
      fun y => by simp only [ell_flip]; ring
    have hA := (denA_pos hw hp hq hx hy hxy).ne'
    have hB := (denB_pos hp hq hx hy hxy).ne'
    refine ((((deriv_denB p q x y).log hB).sub
      ((deriv_denA w p q x y).log hA)).const_mul _).congr_deriv ?_
    field_simp
    simp only [denA, denB]
    ring

include hw hp hq in
/-- Second reduction: `p x² y² (1 - 2x)(1 - 2y) / (A² B)` against `x y² (1 - 2y) / A²`. -/
private theorem std_two :
    HZ fun z : ℝ × ℝ => p * z.1 ^ 2 * z.2 ^ 2 * (1 - 2 * z.1) * (1 - 2 * z.2) /
        (denA w p q z.1 z.2 ^ 2 * denB p q z.1 z.2 ^ 1) -
      z.1 * z.2 ^ 2 * (1 - 2 * z.2) / denA w p q z.1 z.2 ^ 2 := by
  have hi : IntegrableOn (fun z : ℝ × ℝ => p * z.1 ^ 2 * z.2 ^ 2 * (1 - 2 * z.1) * (1 - 2 * z.2) /
        (denA w p q z.1 z.2 ^ 2 * denB p q z.1 z.2 ^ 1) -
      z.1 * z.2 ^ 2 * (1 - 2 * z.2) / denA w p q z.1 z.2 ^ 2) tri :=
    (int_overAB hw hp hq (by fun_prop) 2 1).sub (int_overA hw hp hq (by fun_prop) 2)
  by_cases hδ : w - p - q = 0
  · refine integral_exact
      (V := fun x y => -(1 - 2 * y) / 2 * (1 * (x * y) / denA w p q x y) ^ 2)
      (V' := fun x y => p * x ^ 2 * y ^ 2 * (1 - 2 * x) * (1 - 2 * y) /
        (denA w p q x y ^ 2 * denB p q x y ^ 1) - x * y ^ 2 * (1 - 2 * y) / denA w p q x y ^ 2)
      (fun x y hx hy hxy => ?_) hi (fun y => by simp) fun y => by rw [denA_flip]; ring
    have hA := (denA_pos hw hp hq hx hy hxy).ne'
    have hB : denB p q x y = denA w p q x y := by
      obtain rfl : w = p + q := by linarith
      unfold denA denB; ring
    refine ((((deriv_xy 1 x y).div (deriv_denA w p q x y) hA).pow 2).const_mul _).congr_deriv ?_
    rw [hB]
    obtain rfl : w = p + q := by linarith
    simp only [Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    simp only [denA]
    ring
  · refine integral_exact (V := fun x y => (1 - 2 * y) *
        (1 / (w - p - q) ^ 2 * ell w p q x y + 1 / (w - p - q) * (x * y) / denA w p q x y))
      (V' := fun x y => p * x ^ 2 * y ^ 2 * (1 - 2 * x) * (1 - 2 * y) /
        (denA w p q x y ^ 2 * denB p q x y ^ 1) - x * y ^ 2 * (1 - 2 * y) / denA w p q x y ^ 2)
      (fun x y hx hy hxy => ?_) hi (fun y => by simp [ell_left])
      fun y => by simp only [ell_flip, denA_flip]; ring
    have hA := (denA_pos hw hp hq hx hy hxy).ne'
    have hB := (denB_pos hp hq hx hy hxy).ne'
    refine ((((((deriv_denB p q x y).log hB).sub
      ((deriv_denA w p q x y).log hA)).const_mul _).add
      ((deriv_xy _ x y).div (deriv_denA w p q x y) hA)).const_mul _).congr_deriv ?_
    field_simp
    simp only [denA, denB]
    ring

private theorem clear_three {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (a b c d : ℝ) :
    (a / (A ^ 2 * B ^ 1) + b / (A ^ 1 * B ^ 2) - c / A ^ 2 - d / (A ^ 1 * B ^ 1)) * (A * B) ^ 2 =
      a * B + b * A - c * B ^ 2 - d * (A * B) := by
  field_simp

include hw hp hq in
/-- Third reduction, for the sum of the two mixed terms. -/
private theorem std_three :
    HZ fun z : ℝ × ℝ => p * z.1 * z.2 * (1 - z.1 - z.2) * (1 - 2 * z.1) * (1 - 2 * z.2) *
        (z.1 - z.2) / (denA w p q z.1 z.2 ^ 2 * denB p q z.1 z.2 ^ 1) +
      p * z.1 * z.2 * (1 - z.1 - z.2) * (1 - 2 * z.1) * (1 - 2 * z.2) * (z.1 - z.2) /
        (denA w p q z.1 z.2 ^ 1 * denB p q z.1 z.2 ^ 2) -
      z.2 * (1 - z.1 - z.2) * (z.1 - z.2) * (1 - 2 * z.2) / denA w p q z.1 z.2 ^ 2 -
      z.1 * z.2 * (1 - 2 * z.1) * (1 - 2 * z.2) /
        (denA w p q z.1 z.2 ^ 1 * denB p q z.1 z.2 ^ 1) := by
  refine integral_exact
    (V := fun x y => -(1 - 2 * y) * (x * y) * ((1 - x - y) * (x - y)) /
      (denA w p q x y * denB p q x y))
    (V' := fun x y => p * x * y * (1 - x - y) * (1 - 2 * x) * (1 - 2 * y) * (x - y) /
        (denA w p q x y ^ 2 * denB p q x y ^ 1) +
      p * x * y * (1 - x - y) * (1 - 2 * x) * (1 - 2 * y) * (x - y) /
        (denA w p q x y ^ 1 * denB p q x y ^ 2) -
      y * (1 - x - y) * (x - y) * (1 - 2 * y) / denA w p q x y ^ 2 -
      x * y * (1 - 2 * x) * (1 - 2 * y) / (denA w p q x y ^ 1 * denB p q x y ^ 1))
    (fun x y hx hy hxy => ?_)
    ((((int_overAB hw hp hq (by fun_prop) 2 1).add (int_overAB hw hp hq (by fun_prop) 1 2)).sub
      (int_overA hw hp hq (by fun_prop) 2)).sub (int_overAB hw hp hq (by fun_prop) 1 1))
    (fun y => by simp) fun y => by simp
  have hA := (denA_pos hw hp hq hx hy hxy).ne'
  have hB := (denB_pos hp hq hx hy hxy).ne'
  have hz : HasDerivAt (fun x : ℝ => (1 - x - y) * (x - y)) (1 - 2 * x) x := by
    have h := ((((hasDerivAt_id x).const_sub 1).sub_const y).mul ((hasDerivAt_id x).sub_const y))
    exact h.congr_deriv (by simp only [id]; ring)
  refine (((deriv_xy _ x y).mul hz).div ((deriv_denA w p q x y).mul (deriv_denB p q x y))
    (mul_ne_zero hA hB)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [div_eq_iff (pow_ne_zero 2 (mul_ne_zero hA hB)), clear_three hA hB]
  simp only [denA, denB]
  ring

/-! ### The reductions in the mirrored form -/

private theorem denA_swap (w p q x y : ℝ) : denA w q p y x = denA w p q x y := by
  unfold denA; ring

private theorem denB_swap (p q x y : ℝ) : denB q p y x = denB p q x y := by
  unfold denB; ring

include hw hp hq in
private theorem std_one' :
    HZ fun z : ℝ × ℝ => q * z.1 * z.2 * (1 - 2 * z.1) * (1 - 2 * z.2) /
        (denA w p q z.1 z.2 ^ 1 * denB p q z.1 z.2 ^ 1) -
      z.1 * (1 - 2 * z.1) / denA w p q z.1 z.2 ^ 1 := by
  refine (std_one hw hq hp).swap.congr fun z => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, denA_swap w q p, denB_swap q p]
  ring

include hw hp hq in
private theorem std_two' :
    HZ fun z : ℝ × ℝ => q * z.1 ^ 2 * z.2 ^ 2 * (1 - 2 * z.1) * (1 - 2 * z.2) /
        (denA w p q z.1 z.2 ^ 2 * denB p q z.1 z.2 ^ 1) -
      z.1 ^ 2 * z.2 * (1 - 2 * z.1) / denA w p q z.1 z.2 ^ 2 := by
  refine (std_two hw hq hp).swap.congr fun z => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, denA_swap w q p, denB_swap q p]
  ring

end Den

/-! ### Permutations of the corners -/

/-- A map which permutes the corners of the triangle. -/
private def Perm (τ : ℝ × ℝ → ℝ × ℝ) : Prop := ∀ S : ℝ × ℝ → ℝ, IntegrableOn S tri →
  IntegrableOn (fun z => S (τ z)) tri ∧ ∫ z in tri, S (τ z) = ∫ z in tri, S z

private theorem perm_id : Perm fun z => z := fun _ h => ⟨h, rfl⟩

private theorem perm_swap : Perm Prod.swap := fun S h =>
  ⟨integrableOn_tri_swap h, setIntegral_tri_swap S⟩

private theorem perm_shear : Perm triShear := fun S h =>
  ⟨integrableOn_tri_shear h, setIntegral_tri_shear S⟩

private theorem Perm.comp {τ τ' : ℝ × ℝ → ℝ × ℝ} (h : Perm τ) (h' : Perm τ') :
    Perm fun z => τ (τ' z) := fun S hS =>
  have h1 := h S hS
  have h2 := h' _ h1.1
  ⟨h2.1, h2.2.trans h1.2⟩

private theorem finish {f : ℝ → ℝ → ℝ} {S E : ℝ × ℝ → ℝ} {τ : ℝ × ℝ → ℝ × ℝ} (hτ : Perm τ)
    (hS : IntegrableOn S tri) (hE : HZ E) (h : ∀ z ∈ tri, f z.1 z.2 = S (τ z) + E z) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f x y = ∫ z in tri, S z := by
  obtain ⟨h1, h2⟩ := hτ S hS
  have hf : IntegrableOn (fun z : ℝ × ℝ => f z.1 z.2) tri :=
    (h1.add hE.1).congr_fun (fun z hz => (h z hz).symm) measurableSet_tri
  rw [← setIntegral_tri_interval hf, setIntegral_congr_fun measurableSet_tri h,
    integral_add h1 hE.1, hE.2, add_zero, h2]

/-! ### The twelve terms -/

section Terms

variable {s₁ s₂ s₃ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃)

include h₁ h₂ h₃ in
private theorem std_integrable (i : Fin 12) :
    IntegrableOn (fun z => loopStd s₁ s₂ s₃ z.1 z.2 i) tri := by
  refine integrable_of_cont ?_
  have hD : ContinuousOn (fun z : ℝ × ℝ => denA s₃ s₁ s₂ z.1 z.2) ctri :=
    (cont_denA s₃ s₁ s₂).continuousOn
  have hpos (z : ℝ × ℝ) (hz : z ∈ ctri) : 0 < denA s₃ s₁ s₂ z.1 z.2 :=
    denA_pos h₃ h₁ h₂ hz.1 hz.2.1 hz.2.2
  obtain ⟨D, he⟩ : ∃ D : ℝ × ℝ → ℝ, ∀ z : ℝ × ℝ, denA s₃ s₁ s₂ z.1 z.2 = D z :=
    ⟨_, fun _ => rfl⟩
  simp only [he] at hD hpos
  unfold loopStd
  simp only [he]
  fin_cases i <;>
    simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    fun_prop (disch := intro z hz; first | (have := hpos z hz; positivity) | fail)

/-- The denominator after each of the permutations. -/
private theorem denA_shear (x y : ℝ) :
    denA s₃ s₁ s₂ x (1 - x - y) = denA s₁ s₃ s₂ x y := by unfold denA; ring

private theorem denA_rot (x y : ℝ) :
    denA s₃ s₁ s₂ y (1 - y - x) = denA s₁ s₂ s₃ x y := by unfold denA; ring

private theorem denA_flop (x y : ℝ) :
    denA s₃ s₁ s₂ (1 - y - x) y = denA s₂ s₁ s₃ x y := by unfold denA; ring

private theorem perm_rot : Perm fun z => triShear z.swap := perm_shear.comp perm_swap

private theorem perm_flop : Perm fun z => (triShear z.swap).swap := perm_swap.comp perm_rot

include h₁ h₂ h₃ in
private theorem std_term (i : Fin 12) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), loopInt s₁ s₂ s₃ x y i =
      ∫ z in tri, loopStd s₁ s₂ s₃ z.1 z.2 i := by
  have hS := std_integrable h₁ h₂ h₃ i
  have n₁ := h₁.ne'
  have n₂ := h₂.ne'
  have a₀ (z : ℝ × ℝ) (hz : z ∈ tri) := (denA_pos h₃ h₁ h₂ hz.1.le hz.2.1.le hz.2.2.le).ne'
  have a₁ (z : ℝ × ℝ) (hz : z ∈ tri) := (denA_pos h₁ h₃ h₂ hz.1.le hz.2.1.le hz.2.2.le).ne'
  have a₂ (z : ℝ × ℝ) (hz : z ∈ tri) := (denA_pos h₁ h₂ h₃ hz.1.le hz.2.1.le hz.2.2.le).ne'
  have a₃ (z : ℝ × ℝ) (hz : z ∈ tri) := (denA_pos h₂ h₁ h₃ hz.1.le hz.2.1.le hz.2.2.le).ne'
  have b₁ (z : ℝ × ℝ) (hz : z ∈ tri) := (denB_pos h₃ h₂ hz.1.le hz.2.1.le hz.2.2.le).ne'
  have b₂ (z : ℝ × ℝ) (hz : z ∈ tri) := (denB_pos h₂ h₃ hz.1.le hz.2.1.le hz.2.2.le).ne'
  have b₃ (z : ℝ × ℝ) (hz : z ∈ tri) := (denB_pos h₁ h₂ hz.1.le hz.2.1.le hz.2.2.le).ne'
  have b₄ (z : ℝ × ℝ) (hz : z ∈ tri) := (denB_pos h₁ h₃ hz.1.le hz.2.1.le hz.2.2.le).ne'
  fin_cases i
  · refine finish perm_shear hS ((std_one' h₁ h₃ h₂).mul (-16 / s₂)) fun z hz => ?_
    have hA := a₁ z hz
    have hB := b₁ z hz
    simp only [loopInt, loopP, loopStd, triShear, denA_shear, Fin.zero_eta, Matrix.cons_val]
    generalize denA s₁ s₃ s₂ z.1 z.2 = A at *
    generalize denB s₃ s₂ z.1 z.2 = B at *
    field_simp
    ring
  · refine finish perm_rot hS ((std_one h₁ h₂ h₃).mul (-16 / s₂)) fun z hz => ?_
    have hA := a₂ z hz
    have hB := b₂ z hz
    simp only [loopInt, loopP, loopStd, triShear, Prod.fst_swap, Prod.snd_swap, denA_rot,
      Fin.mk_one, Matrix.cons_val]
    generalize denA s₁ s₂ s₃ z.1 z.2 = A at *
    generalize denB s₂ s₃ z.1 z.2 = B at *
    field_simp
    ring
  · refine finish perm_id hS ((std_one h₃ h₁ h₂).mul (-32 / s₁)) fun z hz => ?_
    have hA := a₀ z hz
    have hB := b₃ z hz
    simp only [loopInt, loopQ, loopStd, Fin.reduceFinMk, Matrix.cons_val]
    generalize denA s₃ s₁ s₂ z.1 z.2 = A at *
    generalize denB s₁ s₂ z.1 z.2 = B at *
    field_simp
    ring
  · refine finish perm_flop hS ((std_one h₂ h₁ h₃).mul (-32 / s₁)) fun z hz => ?_
    have hA := a₃ z hz
    have hB := b₄ z hz
    simp only [loopInt, loopQ, loopStd, triShear, Prod.fst_swap, Prod.snd_swap, denA_flop,
      Fin.reduceFinMk, Matrix.cons_val]
    generalize denA s₂ s₁ s₃ z.1 z.2 = A at *
    generalize denB s₁ s₃ z.1 z.2 = B at *
    field_simp
    ring
  · refine finish perm_shear hS (HZ.zero) fun z hz => ?_
    have hA := a₁ z hz
    simp only [loopInt, loopR, loopStd, triShear, denA_shear, Fin.reduceFinMk, Matrix.cons_val]
    generalize denA s₁ s₃ s₂ z.1 z.2 = A at *
    ring
  · refine finish perm_swap hS (HZ.zero) fun z hz => ?_
    simp only [loopInt, loopR, loopStd, Prod.fst_swap, Prod.snd_swap, Fin.reduceFinMk,
      Matrix.cons_val]
    rw [show denA s₃ s₁ s₂ z.2 z.1 = denA s₃ s₂ s₁ z.1 z.2 from denA_swap _ _ _ _ _]
    ring
  · refine finish perm_rot hS (HZ.zero) fun z hz => ?_
    have hA := a₂ z hz
    simp only [loopInt, loopR, loopStd, triShear, Prod.fst_swap, Prod.snd_swap, denA_rot,
      Fin.reduceFinMk, Matrix.cons_val]
    generalize denA s₁ s₂ s₃ z.1 z.2 = A at *
    ring
  · refine finish perm_shear hS ((std_two' h₁ h₃ h₂).mul (-32 / s₂)) fun z hz => ?_
    have hA := a₁ z hz
    have hB := b₁ z hz
    simp only [loopInt, loopS, loopStd, triShear, denA_shear, Fin.reduceFinMk, Matrix.cons_val]
    generalize denA s₁ s₃ s₂ z.1 z.2 = A at *
    generalize denB s₃ s₂ z.1 z.2 = B at *
    field_simp
    ring
  · refine finish perm_id hS ((std_two h₃ h₁ h₂).mul (-32 / s₁)) fun z hz => ?_
    have hA := a₀ z hz
    have hB := b₃ z hz
    simp only [loopInt, loopS, loopStd, Fin.reduceFinMk, Matrix.cons_val]
    generalize denA s₃ s₁ s₂ z.1 z.2 = A at *
    generalize denB s₁ s₂ z.1 z.2 = B at *
    field_simp
    ring
  · refine finish perm_shear hS (HZ.zero) fun z hz => ?_
    have hA := a₁ z hz
    simp only [loopInt, loopT, loopStd, triShear, denA_shear, Fin.reduceFinMk, Matrix.cons_val]
    generalize denA s₁ s₃ s₂ z.1 z.2 = A at *
    ring
  · refine finish perm_flop hS (((std_three h₂ h₁ h₃).mul (16 / s₁)).add ((std_one h₂ h₁ h₃).mul
      (16 / (s₁ * s₁)))) fun z hz => ?_
    have hA := a₃ z hz
    have hB := b₄ z hz
    simp only [loopInt, loopU, loopStd, triShear, Prod.fst_swap, Prod.snd_swap, denA_flop,
      Fin.reduceFinMk, Matrix.cons_val]
    generalize denA s₂ s₁ s₃ z.1 z.2 = A at *
    generalize denB s₁ s₃ z.1 z.2 = B at *
    field_simp
    ring
  · refine finish perm_id hS (((std_three h₃ h₁ h₂).mul (-16 / s₁)).add
      ((std_one' h₃ h₁ h₂).mul (-16 / (s₁ * s₂)))) fun z hz => ?_
    have hA := a₀ z hz
    have hB := b₃ z hz
    simp only [loopInt, loopU, loopStd, Fin.reduceFinMk, Matrix.cons_val]
    generalize denA s₃ s₁ s₂ z.1 z.2 = A at *
    generalize denB s₁ s₂ z.1 z.2 = B at *
    field_simp
    ring
end Terms

/-- **The loop functions with a single denominator.** -/
theorem loopStdForm : LoopStdForm := by
  intro Q₁ Q₂ t h₁ h₂ ht ht' i
  have h₃ : 0 < thirdSq Q₁ Q₂ t := by
    unfold thirdSq
    have h := mul_pos (mul_pos h₁ h₂) (neg_lt_iff_pos_add.1 ht)
    nlinarith [sq_nonneg (Q₁ - Q₂), mul_pos h₁ h₂]
  exact std_term (pow_pos h₁ 2) (pow_pos h₂ 2) h₃ i

end QED.TotalProof.Lbl

end
