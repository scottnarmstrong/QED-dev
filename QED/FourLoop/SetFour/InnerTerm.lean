/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerScale

/-!
# Group IV(d): bounds for one order of the loop at fixed Feynman parameters

* `ringTerm_sub_le`: the difference of the values of `ringTerm` at two momenta is at most a
  constant times `(|k - k'| / (1 + |k|) + |k - k'| / (1 + |k'|))^(1/2)` times a weight in the
  Feynman parameters;
* `slopeTerm`, `hasDerivAt_ringTerm`: the derivative of `ringTerm` when all momenta are scaled;
* `slopeTerm_sub_le`: the same bound for this derivative.
-/

@[expose] public section

open Complex MeasureTheory Matrix
open QED.TotalProof.Lbl (gammaE slashE numE)

namespace QED.FourLoop.InnerLight

variable {σ : Equiv.Perm (Fin 3)} {w w' : (Fin 3 → ℝ) → ℝ} {m n : ℤ}

/-! ### Matrices -/

/-- All entries of the matrix grow with the power `n` of the scale. -/
def MatGrow (σ : Equiv.Perm (Fin 3)) (n : ℤ) (w : (Fin 3 → ℝ) → ℝ)
    (A : (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → Spin) : Prop :=
  ∀ i j, Grow σ n w fun x k => A x k i j

private theorem MatGrow.mul {A B : (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → Spin}
    (hA : MatGrow σ m w A) (hB : MatGrow σ n w' B) :
    MatGrow σ (m + n) (fun x => w x * w' x) fun x k => A x k * B x k := fun i j =>
  (Grow.sum Finset.univ fun l _ => (hA i l).mul (hB l j)).congr fun _ _ _ _ => Matrix.mul_apply

private theorem matGrow_const (A : Spin) : MatGrow σ 0 (fun _ => 1) fun _ _ => A :=
  fun i j => grow_const (A i j)

private theorem MatGrow.mono {A : (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → Spin}
    (hA : MatGrow σ n w A) (h : ∀ x ∈ inside, w x ≤ w' x) : MatGrow σ n w' A :=
  fun i j => (hA i j).mono h

/-- The product of the weights of the four lines. -/
noncomputable def ringWeight (x : Fin 3 → ℝ) : ℝ := ∏ j, lineWeight j x

theorem one_le_ringWeight {x : Fin 3 → ℝ} (hx : x ∈ inside) : 1 ≤ ringWeight x := by
  rw [ringWeight, Fin.prod_univ_four]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_lineWeight 0 hx) (one_le_lineWeight 1 hx))
    (one_le_lineWeight 2 hx)) (one_le_lineWeight 3 hx)

private theorem grow_word (H : Fin 4 → Spin) {N : Fin 4 → ℤ}
    {M : Fin 4 → (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → Spin}
    (h : ∀ j, MatGrow σ (N j) (lineWeight j) (M j)) (hn : N 0 + N 1 + N 2 + N 3 = n) :
    Grow σ n ringWeight fun x k => ringWord H fun j => M j x k := by
  have h1 := ((((((((matGrow_const (σ := σ) (H 0)).mul (h 0)).mul (matGrow_const (H 1))).mul
    (h 1)).mul (matGrow_const (H 2))).mul (h 2)).mul (matGrow_const (H 3))).mul (h 3))
  have h2 := Grow.sum Finset.univ fun i _ => h1 i i
  have e : 0 + N 0 + 0 + N 1 + 0 + N 2 + 0 + N 3 = n := by rw [← hn]; ring
  rw [e] at h2
  refine h2.mono fun x _ => le_of_eq ?_
  rw [ringWeight, Fin.prod_univ_four]
  ring

/-- The numerator of the line `j`. -/
noncomputable def lineNum (o : Fin 4 → Fin 4) (j : Fin 4) (x : Fin 3 → ℝ)
    (k : Fin 4 → Fin 4 → ℂ) : Spin :=
  numE 1 (ringMom o k j - ringMean o k (weights x))

private theorem grow_slash (j : Fin 4) : MatGrow σ 1 (lineWeight j) fun x k =>
    lineNum (order σ) j x k - 1 := by
  intro a b
  refine (Grow.sum (σ := σ) Finset.univ fun μ _ =>
    (grow_line j μ).const_mul (-gammaE μ a b)).congr fun x _ k _ => ?_
  simp only [lineNum, numE, slashE, ofReal_one, one_smul, sub_sub_cancel_left, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => by ring

private theorem grow_num (j : Fin 4) : MatGrow σ 1 (lineWeight j) (lineNum (order σ) j) := by
  intro a b
  have h : Grow σ 1 (lineWeight j) fun _ _ => (1 : Spin) a b :=
    (grow_one_const _).mono fun x hx => one_le_lineWeight j hx
  refine ((grow_slash j a b).add h).congr fun x _ k _ => ?_
  simp

/-! ### The derivative in the scale -/

/-- The derivative of a word, when the derivatives of the four factors are `M'`. -/
noncomputable def wordSlope (H M M' : Fin 4 → Spin) : ℂ :=
  ∑ l, ringWord H (Function.update M l (M' l))

/-- The derivative of the words with one contracted pair. -/
noncomputable def wordSlope₂ (H M M' : Fin 4 → Spin) : ℂ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i, ∑ ν : Fin 4,
    wordSlope H (Function.update (Function.update M i (gammaE ν)) j (gammaE ν))
      (Function.update (Function.update M' i 0) j 0)

/-- The derivative of `ringTerm`, when all momenta are scaled by a common factor, times this
factor. -/
noncomputable def slopeTerm (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4)
    (x : Fin 4 → ℝ) : ℂ :=
  let H := fun j => gammaE (ν (o j))
  let S := fun j => numE 1 (ringMom o k j - ringMean o k x)
  let D := ringDen o k x
  wordSlope H S (fun j => S j - 1) / D ^ 2 - 4 * ringWord H S * (D - 1) / D ^ 3 +
    wordSlope₂ H S (fun j => S j - 1) / (2 * D) - ringWord₂ H S * (D - 1) / D ^ 2 -
    (D - 1) / (2 * D) * ringWord₄ H

private theorem hasDerivAt_mul {A B : ℝ → Spin} {A' B' : Spin} {τ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) τ)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) τ) (i j : Fin 4) :
    HasDerivAt (fun s => (A s * B s) i j) ((A' * B τ + A τ * B') i j) τ := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hA i l).mul (hB l j)

private theorem hasDerivAt_word (H : Fin 4 → Spin) {M : Fin 4 → ℝ → Spin} {M' : Fin 4 → Spin}
    {τ : ℝ} (h : ∀ l i j, HasDerivAt (fun s => M l s i j) (M' l i j) τ) :
    HasDerivAt (fun s => ringWord H fun l => M l s) (wordSlope H (fun l => M l τ) M') τ := by
  have hc (A : Spin) (i j : Fin 4) : HasDerivAt (fun _ : ℝ => A i j) ((0 : Spin) i j) τ :=
    hasDerivAt_const τ (A i j)
  have h1 := hasDerivAt_mul (hasDerivAt_mul (hasDerivAt_mul (hasDerivAt_mul (hasDerivAt_mul
    (hasDerivAt_mul (hasDerivAt_mul (hc (H 0)) (h 0)) (hc (H 1))) (h 1)) (hc (H 2))) (h 2))
    (hc (H 3))) (h 3)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i i
  refine h2.congr_deriv ?_
  change trace _ = _
  simp only [wordSlope, ringWord, Fin.sum_univ_four, ← Matrix.trace_add]
  congr 1
  simp [Function.update]
  noncomm_ring

private theorem wordSlope_smul (H M M' : Fin 4 → Spin) (c : ℂ) :
    wordSlope H M (fun l => c • M' l) = c * wordSlope H M M' := by
  rw [wordSlope, wordSlope, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  fin_cases l <;>
    simp [ringWord, Function.update, Matrix.trace_smul]

theorem ringMom_smul (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (c : ℂ) (j : Fin 4) :
    ringMom o (c • k) j = c • ringMom o k j := by
  simp [ringMom, Finset.smul_sum]

theorem ringMean_smul (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (c : ℂ) (x : Fin 4 → ℝ) :
    ringMean o (c • k) x = c • ringMean o k x := by
  simp only [ringMean, ringMom_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem ringDen_smul (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (c : ℂ) (x : Fin 4 → ℝ) :
    ringDen o (c • k) x = 1 + c ^ 2 * (ringDen o k x - 1) := by
  have h (v : Fin 4 → ℂ) : sqC (c • v) = c ^ 2 * sqC v := by
    simp [sqC, mul_pow, Finset.mul_sum]
  simp only [ringDen, ringMom_smul, ringMean_smul, h, mul_sub, mul_add, Finset.mul_sum]
  have (j : Fin 4) : (x j : ℂ) * (c ^ 2 * sqC (ringMom o k j)) =
    c ^ 2 * ((x j : ℂ) * sqC (ringMom o k j)) := by ring
  simp only [this]
  ring

/-- The derivative of one order of the loop when all momenta are scaled. -/
theorem hasDerivAt_ringTerm (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4)
    (x : Fin 4 → ℝ) {τ : ℝ} (hτ : τ ≠ 0) (hD : 0 < (ringDen o ((τ : ℂ) • k) x).re) :
    HasDerivAt (fun s : ℝ => ringTerm o ((s : ℂ) • k) ν x)
      ((τ : ℂ)⁻¹ * slopeTerm o ((τ : ℂ) • k) ν x) τ := by
  have hc : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ
  have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 τ := ofRealCLM.hasDerivAt
  set H := fun j => gammaE (ν (o j)) with hH
  set M := fun (j : Fin 4) (s : ℝ) =>
    numE 1 (ringMom o ((s : ℂ) • k) j - ringMean o ((s : ℂ) • k) x) with hM
  have hMe (j : Fin 4) (s : ℝ) : M j s = 1 - (s : ℂ) • slashE (ringMom o k j - ringMean o k x) := by
    simp only [hM, numE, ofReal_one, one_smul, ringMom_smul, ringMean_smul, ← smul_sub, slashE,
      Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  have hS (l i j : Fin 4) : HasDerivAt (fun s => M l s i j) (((τ : ℂ)⁻¹ • (M l τ - 1)) i j) τ := by
    have h1 := ((hid.mul_const (slashE (ringMom o k l - ringMean o k x) i j)).const_sub
      ((1 : Spin) i j))
    simp only [hMe, sub_sub_cancel_left, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine h1.congr_deriv ?_
    field_simp
  have hd : HasDerivAt (fun s : ℝ => ringDen o ((s : ℂ) • k) x)
      ((τ : ℂ)⁻¹ * (2 * (ringDen o ((τ : ℂ) • k) x - 1))) τ := by
    simp only [ringDen_smul]
    refine (((hid.pow 2).mul_const (ringDen o k x - 1)).const_add 1).congr_deriv ?_
    field_simp
    ring
  have hN := hasDerivAt_word H hS
  rw [wordSlope_smul H _ (fun l => M l τ - 1)] at hN
  have hN2 : HasDerivAt (fun s => ringWord₂ H fun l => M l s)
      ((τ : ℂ)⁻¹ * wordSlope₂ H (fun l => M l τ) fun l => M l τ - 1) τ := by
    simp only [ringWord₂, wordSlope₂, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      HasDerivAt.fun_sum fun μ _ => ?_
    have h1 := hasDerivAt_word H (τ := τ)
      (M := fun l s => Function.update (Function.update (fun l => M l s) i (gammaE μ)) j
        (gammaE μ) l)
      (M' := fun l => (τ : ℂ)⁻¹ •
        Function.update (Function.update (fun l => M l τ - 1) i 0) j 0 l) (by
      intro l a b
      by_cases hj : l = j
      · subst hj
        simpa using hasDerivAt_const τ _
      by_cases hi : l = i
      · subst hi
        simpa [hj] using hasDerivAt_const τ _
      · simpa [hj, hi] using hS l a b)
    rwa [wordSlope_smul] at h1
  have hD0 : ringDen o ((τ : ℂ) • k) x ≠ 0 := by
    intro h
    rw [h] at hD
    exact lt_irrefl _ hD
  have hlog := hd.clog_real (Or.inl hD)
  have hall := ((hN.div (hd.pow 2) (pow_ne_zero 2 hD0)).add
    (hN2.div (hd.const_mul 2) (mul_ne_zero two_ne_zero hD0))).sub
    ((hlog.div_const 4).mul_const (ringWord₄ H))
  refine hall.congr_deriv ?_
  simp only [slopeTerm, Pi.pow_apply]
  rw [← hH]
  change _ = (τ : ℂ)⁻¹ * (wordSlope H (fun l => M l τ) (fun l => M l τ - 1) / _ ^ 2 -
    4 * ringWord H (fun l => M l τ) * _ / _ ^ 3 +
    wordSlope₂ H (fun l => M l τ) (fun l => M l τ - 1) / _ -
    ringWord₂ H (fun l => M l τ) * _ / _ ^ 2 - _)
  generalize ringDen o ((τ : ℂ) • k) x = D at *
  generalize wordSlope H _ _ = a
  generalize wordSlope₂ H _ _ = b
  generalize ringWord H _ = c
  generalize ringWord₂ H _ = d
  field_simp
  ring

/-! ### Both functions are bounded and vary slowly -/

private theorem Grow.reg {f : (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → ℂ} (h : Grow σ 0 w f) :
    Reg σ w f := Reg.congr h fun x _ k _ => by simp

private theorem weight_mul (x : Fin 3 → ℝ) (_ : x ∈ inside) : ringWeight x * 1 ≤ ringWeight x :=
  (mul_one _).le

private theorem den_ne {x : Fin 3 → ℝ} (hx : x ∈ inside) {k : Fin 4 → Fin 4 → ℂ} (hk : Wide k)
    (σ : Equiv.Perm (Fin 3)) : ringDen (order σ) k (weights x) ≠ 0 := by
  intro h
  have := hk.ringDen_pos σ (inside_subset hx)
  rw [h] at this
  exact lt_irrefl _ this

private theorem grow_contracted {M : Fin 4 → (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → Spin}
    (hM : ∀ j, MatGrow σ 1 (lineWeight j) (M j)) (A : Spin) (i j l : Fin 4) :
    MatGrow σ (if l = j then 0 else if l = i then 0 else 1) (lineWeight l) fun x k =>
      Function.update (Function.update (fun l => M l x k) i A) j A l := by
  have hA : MatGrow σ 0 (lineWeight l) fun _ _ => A :=
    (matGrow_const A).mono fun x hx => one_le_lineWeight l hx
  by_cases hj : l = j
  · subst hj
    simpa using hA
  by_cases hi : l = i
  · subst hi
    simpa [hj] using hA
  · simpa [hj, hi] using hM l

private theorem order_sum : ∀ i j : Fin 4, i < j →
    (((if (0 : Fin 4) = j then 0 else if (0 : Fin 4) = i then 0 else 1) +
      (if (1 : Fin 4) = j then 0 else if (1 : Fin 4) = i then 0 else 1) +
      (if (2 : Fin 4) = j then 0 else if (2 : Fin 4) = i then 0 else 1) +
      (if (3 : Fin 4) = j then 0 else if (3 : Fin 4) = i then 0 else 1) : ℤ)) = 2 := by
  decide

private theorem grow_word₀ (H : Fin 4 → Spin) : Grow σ 4 ringWeight fun x k =>
    ringWord H fun j => lineNum (order σ) j x k :=
  grow_word H (N := fun _ => 1) (fun j => grow_num j) (by norm_num)

private theorem grow_word₂ (H : Fin 4 → Spin) : Grow σ 2 ringWeight fun x k =>
    ringWord₂ H fun j => lineNum (order σ) j x k :=
  Grow.sum _ fun i _ => Grow.sum _ fun j hj => Grow.sum _ fun μ _ =>
    grow_word H (fun l => grow_contracted (fun j => grow_num j) (gammaE μ) i j l)
      (order_sum i j (Finset.mem_Ioi.1 hj))

private theorem grow_update {N : Fin 4 → ℤ}
    {M M' : Fin 4 → (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → Spin}
    (h : ∀ j, MatGrow σ (N j) (lineWeight j) (M j))
    (h' : ∀ j, MatGrow σ (N j) (lineWeight j) (M' j)) (a l : Fin 4) :
    MatGrow σ (N l) (lineWeight l) fun x k =>
      Function.update (fun l => M l x k) a (M' a x k) l := by
  by_cases ha : l = a
  · subst ha
    simpa using h' l
  · simpa [ha] using h l

private theorem grow_slope₀ (H : Fin 4 → Spin) : Grow σ 4 ringWeight fun x k =>
    wordSlope H (fun j => lineNum (order σ) j x k) fun j => lineNum (order σ) j x k - 1 :=
  Grow.sum _ fun a _ => grow_word H (N := fun _ => 1)
    (fun l => grow_update (N := fun _ => 1) (fun j => grow_num j) (fun j => grow_slash j) a l)
    (by norm_num)

private theorem grow_slope₂ (H : Fin 4 → Spin) : Grow σ 2 ringWeight fun x k =>
    wordSlope₂ H (fun j => lineNum (order σ) j x k) fun j => lineNum (order σ) j x k - 1 := by
  refine Grow.sum _ fun i _ => Grow.sum _ fun j hj => Grow.sum _ fun μ _ =>
    Grow.sum _ fun a _ => ?_
  refine grow_word H (N := fun l => if l = j then 0 else if l = i then 0 else 1)
    (fun l => grow_update (N := fun l => if l = j then 0 else if l = i then 0 else 1)
      (fun j' => grow_contracted (fun j => grow_num j) (gammaE μ) i j j')
      (M' := fun l x k => Function.update (Function.update
        (fun j => lineNum (order σ) j x k - 1) i 0) j 0 l)
      (fun j' => grow_contracted (fun j => grow_slash j) 0 i j j') a l)
    (order_sum i j (Finset.mem_Ioi.1 hj))

private theorem grow_den_one : Grow σ 2 (fun _ => 1) fun x k =>
    ringDen (order σ) k (weights x) - 1 := by
  refine (grow_ringDen.sub ((grow_one_const 1).mul (grow_one_const (σ := σ) 1)
    |>.mono (w' := fun _ => 1) (by simp))).congr fun x _ k _ => by simp

/-- The derivative in the scale is bounded and varies slowly. -/
theorem reg_slopeTerm (ν : Fin 4 → Fin 4) :
    Reg σ ringWeight fun x k => slopeTerm (order σ) k ν (weights x) := by
  set H := fun j => gammaE (ν (order σ j)) with hH
  have i1 := grow_ringDen_inv (σ := σ)
  have i2 := i1.mul i1
  have q := (grow_den_one (σ := σ)).mul i1
  have t1 := ((grow_slope₀ (σ := σ) H).mul i2).mono (w' := ringWeight) (by simp)
  have t2 := ((((grow_word₀ (σ := σ) H).mul i2).mul q).const_mul 4).mono (w' := ringWeight)
    (by simp)
  have t3 := (((grow_slope₂ (σ := σ) H).mul i1).const_mul (1 / 2)).mono (w' := ringWeight)
    (by simp)
  have t4 := (((grow_word₂ (σ := σ) H).mul i1).mul q).mono (w' := ringWeight) (by simp)
  have t5 := (q.const_mul (1 / 2 * ringWord₄ H)).mono (w' := ringWeight)
    fun x hx => by simpa using one_le_ringWeight hx
  refine ((((Grow.sub t1 t2).add t3).sub t4).sub t5).reg.congr fun x hx k hk => ?_
  have hD := den_ne hx hk σ
  simp only [slopeTerm]
  rw [← hH]
  change wordSlope H (fun j => lineNum (order σ) j x k) (fun j => lineNum (order σ) j x k - 1) /
    _ ^ 2 - 4 * ringWord H (fun j => lineNum (order σ) j x k) * _ / _ ^ 3 +
    wordSlope₂ H (fun j => lineNum (order σ) j x k) (fun j => lineNum (order σ) j x k - 1) / _ -
    ringWord₂ H (fun j => lineNum (order σ) j x k) * _ / _ ^ 2 - _ = _
  generalize ringDen (order σ) k (weights x) = D at *
  field_simp

private theorem inv_two_pow (r : ℝ) : (r : ℂ) ^ (-2 : ℤ) = ((r ^ 2)⁻¹ : ℝ) := by
  rw [_root_.zpow_neg, ofReal_inv, ofReal_pow]
  norm_cast

/-- The logarithm of the denominator without that of the scale. -/
private theorem reg_log : Reg σ (fun _ => 1) fun x k =>
    Complex.log (ringDen (order σ) k (weights x)) - 2 * (Real.log (scale σ x k) : ℂ) := by
  set d := fun (x : Fin 3 → ℝ) k => ringDen (order σ) k (weights x) * (scale σ x k : ℂ) ^ (-2 : ℤ)
    with hd
  have hreg : Reg σ (fun _ => 1) d := grow_ringDen
  have hre {x : Fin 3 → ℝ} (hx : x ∈ inside) {k : Fin 4 → Fin 4 → ℂ} (hk : Wide k) :
      1 / 357 ≤ (d x k).re := by
    have hs := scale_pos σ x k
    have h1 := scale_sq_le hk σ hx
    have e : d x k = ((scale σ x k ^ 2)⁻¹ : ℝ) * ringDen (order σ) k (weights x) := by
      simp only [hd]
      rw [inv_two_pow, mul_comm]
    rw [e, re_ofReal_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hlip {a b : ℂ} (ha : 1 / 357 ≤ a.re) (hb : 1 / 357 ≤ b.re) :
      ‖Complex.log a - Complex.log b‖ ≤ 357 * ‖a - b‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := {z : ℂ | 1 / 357 ≤ z.re})
      (f' := fun z => z⁻¹) (fun z hz => ?_) (fun z hz => ?_) (convex_halfSpace_re_ge _) hb ha
    · have hz' : 0 < z.re := lt_of_lt_of_le (by norm_num) hz
      exact (Complex.hasDerivAt_log (Or.inl hz')).hasDerivWithinAt
    · have hz' : 1 / 357 ≤ ‖z‖ := le_trans hz (re_le_norm z)
      rw [norm_inv]
      exact (inv_anti₀ (by norm_num) hz').trans_eq (by norm_num)
  have hlog : Reg σ (fun _ => 1) fun x k => Complex.log (d x k) := by
    obtain ⟨C, hC, h⟩ := hreg
    refine ⟨357 * (C + 1), by positivity, fun x hx => ⟨fun k hk => ?_, fun k k' hk hk' => ?_⟩⟩
    · have h1 := hlip (hre hx hk) (b := 1) (by norm_num)
      rw [Complex.log_one, sub_zero] at h1
      have h2 := norm_sub_le (d x k) 1
      have h3 := (h x hx).1 k hk
      rw [norm_one] at h2
      linarith
    · refine (hlip (hre hx hk) (hre hx hk')).trans ?_
      have h1 := (h x hx).2 k k' hk hk'
      have h2 := move_nonneg σ x k k'
      nlinarith
  refine hlog.congr fun x hx k hk => ?_
  have hs := scale_pos σ x k
  have hsc : (scale σ x k : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hdne : d x k ≠ 0 := by
    intro h
    have := hre hx hk
    rw [h, zero_re] at this
    norm_num at this
  have e : ringDen (order σ) k (weights x) = ((scale σ x k ^ 2 : ℝ) : ℂ) * d x k := by
    simp only [hd]
    rw [inv_two_pow, mul_left_comm, ← ofReal_mul, mul_inv_cancel₀ (pow_pos hs 2).ne', ofReal_one,
      mul_one]
  rw [e, Complex.log_ofReal_mul (by positivity) hdne, Real.log_pow]
  push_cast
  ring

/-- One order of the loop with the logarithm of the scale taken out. -/
theorem reg_ringTerm (ν : Fin 4 → Fin 4) :
    Reg σ ringWeight fun x k => ringTerm (order σ) k ν (weights x) +
      1 / 2 * ringWord₄ (fun j => gammaE (ν (order σ j))) * (Real.log (scale σ x k) : ℂ) := by
  set H := fun j => gammaE (ν (order σ j)) with hH
  have i1 := grow_ringDen_inv (σ := σ)
  have t1 := (((grow_word₀ (σ := σ) H).mul (i1.mul i1))).mono (w' := ringWeight) (by simp)
  have t3 := (((grow_word₂ (σ := σ) H).mul i1).const_mul (1 / 2)).mono (w' := ringWeight)
    (by simp)
  have t5 := ((reg_const (-(1 / 4 * ringWord₄ H))).mul (reg_log (σ := σ))).mono
    (w' := ringWeight) fun x hx => by simpa using one_le_ringWeight hx
  refine ((Grow.add t1 t3).reg.add t5).congr fun x hx k hk => ?_
  have hD := den_ne hx hk σ
  simp only [ringTerm]
  rw [← hH]
  change ringWord H (fun j => lineNum (order σ) j x k) / _ ^ 2 +
    ringWord₂ H (fun j => lineNum (order σ) j x k) / _ - _ + _ = _
  generalize ringDen (order σ) k (weights x) = D at *
  field_simp
  ring

/-! ### The bounds for the differences -/

/-- The distance of two momenta relative to their size. -/
noncomputable def relDist (k k' : Fin 4 → Fin 4 → ℂ) : ℝ :=
  ‖k - k'‖ / (1 + ‖k‖) + ‖k - k'‖ / (1 + ‖k'‖)

theorem relDist_nonneg (k k' : Fin 4 → Fin 4 → ℂ) : 0 ≤ relDist k k' := by
  unfold relDist
  positivity

private theorem size_le_scale {k : Fin 4 → Fin 4 → ℂ} (hk : ∑ j, k j = 0)
    (σ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ} (hx : x ∈ inside) :
    1 + ‖k‖ ≤ ringWeight x * scale σ x k := by
  have pair {i j : Fin 4} (hij : i ≠ j) :
      1 + ‖ringMom (order σ) k i - ringMom (order σ) k j‖ ≤ ringWeight x * scale σ x k := by
    have h1 : 1 + √(weights x i * weights x j) *
        ‖ringMom (order σ) k i - ringMom (order σ) k j‖ ≤ scale σ x k := by
      unfold scale
      have h1 := Finset.single_le_sum (f := fun j => √(weights x i * weights x j) *
        ‖ringMom (order σ) k i - ringMom (order σ) k j‖) (fun j _ => by positivity)
        (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun i => ∑ j, √(weights x i * weights x j) *
        ‖ringMom (order σ) k i - ringMom (order σ) k j‖) (fun j _ => by positivity)
        (Finset.mem_univ i)
      linarith
    have h2 : 1 ≤ ringWeight x * √(weights x i * weights x j) := by
      have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have h3 : lineWeight i x * lineWeight j x ≤ ringWeight x := by
        have h4 : 1 ≤ ∏ l ∈ Finset.univ \ {i, j}, lineWeight l x :=
          Finset.prod_induction _ (fun r : ℝ => 1 ≤ r)
            (fun a b => one_le_mul_of_one_le_of_one_le) le_rfl fun l _ => one_le_lineWeight l hx
        rw [ringWeight, ← Finset.prod_sdiff hsub, Finset.prod_pair hij]
        exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans (one_le_lineWeight i hx))
          (zero_le_one.trans (one_le_lineWeight j hx))) h4
      have hi := Real.sqrt_pos.2 (hx i)
      have hj := Real.sqrt_pos.2 (hx j)
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (weights x i * weights x j))
      refine le_trans (le_of_eq ?_) h4
      rw [Real.sqrt_mul (hx i).le, lineWeight, lineWeight]
      field_simp
    have hw := one_le_ringWeight hx
    have h5 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hw)
    have h6 := mul_le_mul_of_nonneg_right h2
      (norm_nonneg (ringMom (order σ) k i - ringMom (order σ) k j))
    linarith
  obtain ⟨h1, h2, h3, h4, -, -⟩ := ringMom_sub σ hk
  have p1 := pair (by decide : (0 : Fin 4) ≠ 1)
  have p2 := pair (by decide : (1 : Fin 4) ≠ 2)
  have p3 := pair (by decide : (2 : Fin 4) ≠ 3)
  have p0 := pair (by decide : (0 : Fin 4) ≠ 3)
  rw [h1, norm_neg] at p1
  rw [h2, norm_neg] at p2
  rw [h3, norm_neg] at p3
  rw [h4] at p0
  have hall (j : Fin 4) : 1 + ‖k (order σ j)‖ ≤ ringWeight x * scale σ x k := by
    fin_cases j
    · exact p0
    · exact p1
    · exact p2
    · exact p3
  have h0 : 0 ≤ ringWeight x * scale σ x k - 1 := by
    have := hall 0
    linarith [norm_nonneg (k (order σ 0))]
  have : ‖k‖ ≤ ringWeight x * scale σ x k - 1 := by
    refine (pi_norm_le_iff_of_nonneg h0).2 fun m => ?_
    refine Fin.cases ?_ (fun i => ?_) m
    · have := hall 0
      change 1 + ‖k 0‖ ≤ _ at this
      linarith
    · have := hall (σ.symm i).succ
      rw [show order σ (σ.symm i).succ = i.succ by simp [order]] at this
      linarith
  linarith

private theorem move_le {k k' : Fin 4 → Fin 4 → ℂ} (hk : Wide k) (hk' : Wide k')
    (σ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ} (hx : x ∈ inside) :
    move σ x k k' ≤ ringWeight x * relDist k k' := by
  have key {k : Fin 4 → Fin 4 → ℂ} (hk : Wide k) :
      (scale σ x k)⁻¹ ≤ ringWeight x * (1 + ‖k‖)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (scale_pos σ x k), mul_right_comm, ← div_eq_mul_inv,
      one_le_div (by positivity)]
    exact size_le_scale hk.1 σ hx
  have h := mul_le_mul_of_nonneg_left (add_le_add (key hk) (key hk')) (norm_nonneg (k - k'))
  refine h.trans_eq ?_
  rw [relDist, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The weight in the Feynman parameters. -/
noncomputable def rootWeight (x : Fin 3 → ℝ) : ℝ := ringWeight x * √(ringWeight x)

private theorem Reg.sub_le {f : (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → ℂ}
    (hf : Reg σ ringWeight f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ inside, ∀ k k', Wide k → Wide k' →
      ‖f x k - f x k'‖ ≤ C * ringWeight x * √(move σ x k k') := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨2 * C, by positivity, fun x hx k k' hk hk' => ?_⟩
  have hw : 0 ≤ C * ringWeight x := mul_nonneg hC (zero_le_one.trans (one_le_ringWeight hx))
  have hm := move_nonneg σ x k k'
  have hq := Real.sqrt_nonneg (move σ x k k')
  have hs := Real.sq_sqrt hm
  rcases le_total (move σ x k k') 1 with h1 | h1
  · refine ((h x hx).2 k k' hk hk').trans ?_
    have h2 : move σ x k k' ≤ √(move σ x k k') := by
      nlinarith [Real.sqrt_le_one.2 h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 hw, mul_nonneg hw hq]
  · refine (norm_sub_le _ _).trans ((add_le_add ((h x hx).1 k hk) ((h x hx).1 k' hk')).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_sqrt.2 h1) hw]

private theorem log_scale_sub_le (σ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ} (hx : x ∈ inside)
    (k k' : Fin 4 → Fin 4 → ℂ) :
    |Real.log (scale σ x k) - Real.log (scale σ x k')| ≤ 32 * √(move σ x k k') := by
  have key (k k' : Fin 4 → Fin 4 → ℂ) :
      Real.log (scale σ x k) - Real.log (scale σ x k') ≤ 32 * √(move σ x k k') := by
    have hs := scale_pos σ x k
    have hs' := scale_pos σ x k'
    have hm := move_nonneg σ x k k'
    have h1 : scale σ x k / scale σ x k' ≤ 1 + 128 * move σ x k k' := by
      rw [div_le_iff₀ hs']
      have h2 := (abs_le.1 (abs_scale_sub_le σ hx k k')).2
      have h3 : ‖k - k'‖ ≤ move σ x k k' * scale σ x k' := by
        unfold move
        rw [mul_add, add_mul, mul_assoc _ (scale σ x k')⁻¹, inv_mul_cancel₀ hs'.ne', mul_one]
        have : 0 ≤ ‖k - k'‖ * (scale σ x k)⁻¹ * scale σ x k' := by positivity
        linarith
      nlinarith
    set u := √(move σ x k k')
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = move σ x k k' := Real.sq_sqrt hm
    rw [← Real.log_div hs.ne' hs'.ne']
    have h4 : scale σ x k / scale σ x k' ≤ (1 + 16 * u) ^ 2 := by
      refine h1.trans ?_
      rw [← hu2]
      nlinarith [sq_nonneg u]
    have h5 := Real.log_le_log (div_pos hs hs') h4
    rw [Real.log_pow] at h5
    have h6 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 16 * u)
    push_cast at h5
    linarith
  rw [abs_le]
  refine ⟨?_, key k k'⟩
  have h := key k' k
  have e : move σ x k' k = move σ x k k' := by
    unfold move
    rw [norm_sub_rev, add_comm]
  rw [e] at h
  linarith

private theorem finish {k k' : Fin 4 → Fin 4 → ℂ} (hk : Wide k) (hk' : Wide k')
    {x : Fin 3 → ℝ} (hx : x ∈ inside) :
    ringWeight x * √(move σ x k k') ≤ rootWeight x * √(relDist k k') := by
  have hw := zero_le_one.trans (one_le_ringWeight hx)
  rw [rootWeight, mul_assoc, ← Real.sqrt_mul hw]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (move_le hk hk' σ hx)) hw

/-- **The difference of one order of the loop at two momenta.** -/
theorem ringTerm_sub_le (σ : Equiv.Perm (Fin 3)) (ν : Fin 4 → Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ inside, ∀ k k', Wide k → Wide k' →
      ‖ringTerm (order σ) k ν (weights x) - ringTerm (order σ) k' ν (weights x)‖ ≤
        C * (rootWeight x * √(relDist k k')) := by
  obtain ⟨C, hC, h⟩ := (reg_ringTerm (σ := σ) ν).sub_le
  set A := 1 / 2 * ringWord₄ fun j => gammaE (ν (order σ j))
  refine ⟨C + 32 * ‖A‖, by positivity, fun x hx k k' hk hk' => ?_⟩
  have h1 := h x hx k k' hk hk'
  have h2 := log_scale_sub_le σ hx k k'
  have h3 := finish (σ := σ) hk hk' hx
  have hw := one_le_ringWeight hx
  have hq := Real.sqrt_nonneg (move σ x k k')
  have e : ringTerm (order σ) k ν (weights x) - ringTerm (order σ) k' ν (weights x) =
      (ringTerm (order σ) k ν (weights x) + A * (Real.log (scale σ x k) : ℂ) -
        (ringTerm (order σ) k' ν (weights x) + A * (Real.log (scale σ x k') : ℂ))) -
      A * ((Real.log (scale σ x k) - Real.log (scale σ x k') : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  have h4 : √(move σ x k k') ≤ ringWeight x * √(move σ x k k') := le_mul_of_one_le_left hq hw
  have h5 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (h4.trans h3)
    (by norm_num : (0 : ℝ) ≤ 32))) (norm_nonneg A)
  have h6 := mul_le_mul_of_nonneg_left h3 hC
  linarith

/-- **The difference of the derivatives in the scale at two momenta.** -/
theorem slopeTerm_sub_le (σ : Equiv.Perm (Fin 3)) (ν : Fin 4 → Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ inside, ∀ k k', Wide k → Wide k' →
      ‖slopeTerm (order σ) k ν (weights x) - slopeTerm (order σ) k' ν (weights x)‖ ≤
        C * (rootWeight x * √(relDist k k')) := by
  obtain ⟨C, hC, h⟩ := (reg_slopeTerm (σ := σ) ν).sub_le
  refine ⟨C, hC, fun x hx k k' hk hk' => (h x hx k k' hk hk').trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (finish hk hk' hx) hC

end QED.FourLoop.InnerLight

end
