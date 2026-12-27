/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLineSize
public import QED.FourLoop.SetFour.InnerPhoton
public import QED.FourLoop.SetFour.InnerBox

/-!
# Group IV(d): the reflection of the energies

The reflection of the three energies takes the shifted path into its complex conjugate with the
opposite sign of the energies. The charge conjugation `X ↦ B X̄ B⁻¹` fixes the four Minkowski gamma
matrices, so the integrand at the reflected momenta is the complex conjugate of the integrand.

`integral_kernelReg_im`: the integral of the regulated integrand is real, for a loop mass `M ≥ 1`.
For smaller `M` the Feynman denominator could reach the cut of the logarithm.
-/

@[expose] public section

open Complex MeasureTheory Matrix ComplexConjugate
open QED.TotalProof.Lbl (gammaE slashE numE castE restE)

namespace QED.FourLoop.InnerLight

/-! ### The conjugation of spin matrices -/

/-- The matrix of the charge conjugation. -/
def chargeB : Spin := !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]

theorem chargeB_sq : chargeB * chargeB = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chargeB, Matrix.mul_apply, Fin.sum_univ_four]

/-- The conjugation `X ↦ B X̄ B⁻¹`. -/
noncomputable def conjS (X : Spin) : Spin := -(chargeB * X.map conj * chargeB)

theorem conjS_mul (X Y : Spin) : conjS (X * Y) = conjS X * conjS Y := by
  have h : chargeB * X.map conj * chargeB * (chargeB * Y.map conj * chargeB) =
      -(chargeB * (X.map conj * Y.map conj) * chargeB) := by
    calc _ = chargeB * X.map conj * (chargeB * chargeB) * Y.map conj * chargeB := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [chargeB_sq]; simp [Matrix.mul_assoc]
  rw [conjS, conjS, conjS, neg_mul_neg, h, Matrix.map_mul]

theorem conjS_add (X Y : Spin) : conjS (X + Y) = conjS X + conjS Y := by
  have h : (X + Y).map conj = X.map conj + Y.map conj := by ext i j; simp
  rw [conjS, h, mul_add, add_mul, neg_add]; rfl

theorem conjS_smul (c : ℂ) (X : Spin) : conjS (c • X) = conj c • conjS X := by
  have h : (c • X).map conj = conj c • X.map conj := by ext i j; simp
  rw [conjS, h, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]; rfl

theorem conjS_zero : conjS 0 = 0 := by
  have h := conjS_smul 0 0
  simpa using h

theorem conjS_sum {ι : Type*} (s : Finset ι) (f : ι → Spin) :
    conjS (∑ i ∈ s, f i) = ∑ i ∈ s, conjS (f i) :=
  map_sum (AddMonoidHom.mk' conjS conjS_add) f s

theorem conjS_one : conjS 1 = 1 := by
  have h : (1 : Spin).map conj = 1 := by simp
  rw [conjS, h, Matrix.mul_one, chargeB_sq, neg_neg]

theorem trace_conjS (X : Spin) : trace (conjS X) = conj (trace X) := by
  rw [conjS, trace_neg, trace_mul_comm, ← Matrix.mul_assoc, chargeB_sq, neg_one_mul, trace_neg,
    neg_neg]
  simp [trace]

/-- The sign of an index under the reflection. -/
def sign (μ : Fin 4) : ℂ := if μ = 0 then -1 else 1

theorem sign_mul_self (μ : Fin 4) : sign μ * sign μ = 1 := by
  unfold sign; split_ifs <;> norm_num

theorem sign_succ (k : Fin 3) : sign k.succ = 1 := by simp [sign, Fin.succ_ne_zero]

theorem conjS_gammaE (μ : Fin 4) : conjS (gammaE μ) = sign μ • gammaE μ := by
  ext i j
  simp only [conjS, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
    Matrix.smul_apply]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [chargeB, gammaE, Dirac.gamma, sign]

theorem conjS_rest : conjS rest = rest := by
  rw [rest, conjS_add, conjS_one, gamma_zero_eq, conjS_smul, conjS_gammaE]
  simp [sign]

/-- The complex conjugate with the opposite sign of the energy. -/
def tconj (v : Fin 4 → ℂ) : Fin 4 → ℂ := fun μ => sign μ * conj (v μ)

theorem tconj_add (v w : Fin 4 → ℂ) : tconj (v + w) = tconj v + tconj w := by
  funext μ; simp [tconj, mul_add]

theorem tconj_smul (t : ℝ) (v : Fin 4 → ℂ) : tconj ((t : ℂ) • v) = (t : ℂ) • tconj v := by
  funext μ; simp [tconj]; ring

theorem tconj_neg (v : Fin 4 → ℂ) : tconj (-v) = -tconj v := by
  funext μ; simp [tconj]

theorem tconj_sub (v w : Fin 4 → ℂ) : tconj (v - w) = tconj v - tconj w := by
  rw [sub_eq_add_neg, tconj_add, tconj_neg, ← sub_eq_add_neg]

theorem tconj_zero : tconj 0 = 0 := by funext μ; simp [tconj]

theorem tconj_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℂ) :
    tconj (∑ i ∈ s, f i) = ∑ i ∈ s, tconj (f i) :=
  map_sum (AddMonoidHom.mk' tconj tconj_add) f s

theorem conj_sign (μ : Fin 4) : conj (sign μ) = sign μ := by
  unfold sign; split_ifs <;> simp

theorem sqC_tconj (v : Fin 4 → ℂ) : sqC (tconj v) = conj (sqC v) := by
  simp only [sqC, tconj, map_sum, map_pow, mul_pow]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [pow_two (sign μ), sign_mul_self, one_mul]

theorem conjS_slashE (v : Fin 4 → ℂ) : conjS (slashE v) = slashE (tconj v) := by
  simp only [slashE, conjS_sum, conjS_smul, conjS_gammaE, smul_smul, tconj, mul_comm]

theorem conjS_numE (v : Fin 4 → ℂ) : conjS (numE 1 v) = numE 1 (tconj v) := by
  have e (w : Fin 4 → ℂ) : numE 1 w = 1 + (-1 : ℂ) • slashE w := by
    simp [numE, sub_eq_add_neg]
  rw [e, e, conjS_add, conjS_one, conjS_smul, conjS_slashE]
  simp

/-! ### The open line -/

theorem conjS_electron (z : Fin 4 → ℂ) : conjS (electron z) = electron (tconj z) := by
  have h : tconj (restE 1) = restE 1 := by
    funext μ; refine Fin.cases ?_ (fun k => ?_) μ
    · simp [tconj, sign, restE]
    · fin_cases k <;> simp [tconj, restE]
  rw [electron, electron, conjS_smul, conjS_numE, tconj_sub, h, sqC_tconj]
  congr 1
  simp [tconj, sign, map_ofNat]

/-- The sign of four indices. -/
def signs (ν : Fin 4 → Fin 4) : ℂ := ∏ j, sign (ν j)

theorem signs_mul_self (ν : Fin 4 → Fin 4) : signs ν * signs ν = 1 := by
  rw [signs, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => sign_mul_self _

theorem conj_signs (ν : Fin 4 → Fin 4) : conj (signs ν) = signs ν := by
  simp [signs, conj_sign]

theorem conjS_lineWord (ν : Fin 4 → Fin 4) (X : Fin 3 → Spin) :
    conjS (lineWord ν X) = signs ν • lineWord ν fun j => conjS (X j) := by
  simp only [lineWord, conjS_mul, conjS_gammaE, signs, Fin.prod_univ_four, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  congr 1
  ring

private theorem conjS_vec (X Y Z : Spin) :
    (fun j => conjS ((![X, Y, Z] : Fin 3 → Spin) j)) = ![conjS X, conjS Y, conjS Z] := by
  funext j; fin_cases j <;> rfl

theorem conjS_lineOne (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (μ : Fin 4) :
    conjS (lineOne S ν μ) = (signs ν * sign μ) • lineOne (fun j => conjS (S j)) ν μ := by
  have hw (X Y Z : Spin) (c : ℂ) : lineWord ν ![c • X, Y, Z] = c • lineWord ν ![X, Y, Z] ∧
      lineWord ν ![X, c • Y, Z] = c • lineWord ν ![X, Y, Z] ∧
      lineWord ν ![X, Y, c • Z] = c • lineWord ν ![X, Y, Z] := by
    simp [lineWord]
  simp only [lineOne_eq, conjS_add, conjS_lineWord, conjS_vec, conjS_mul, conjS_gammaE,
    Matrix.smul_mul, Matrix.mul_smul, (hw _ _ _ _).1, (hw _ _ _ _).2.1, (hw _ _ _ _).2.2,
    smul_smul, smul_add]

theorem conjS_lineTwo (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (k l : Fin 3) :
    conjS (lineTwo S ν k.succ l.succ) =
      signs ν • lineTwo (fun j => conjS (S j)) ν k.succ l.succ := by
  simp only [lineTwo_eq, conjS_add, conjS_lineWord, conjS_vec, conjS_mul, conjS_gammaE, sign_succ,
    one_smul, smul_add]

theorem lineProj_tconj (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) :
    conj (lineProj z ν) = signs ν * lineProj (fun j => tconj (z j)) ν := by
  set S := fun j => electron (z j) with hS
  have hSc : (fun j => conjS (S j)) = fun j => electron (tconj (z j)) :=
    funext fun j => conjS_electron _
  have e (w : Fin 3 → Fin 4 → ℂ) : lineProj w ν =
      trace (rest * lineOne (fun j => electron (w j)) ν 0) * (-I / 4) -
        1 / 12 * ∑ k : Fin 3, trace (gammaE k.succ * lineOne (fun j => electron (w j)) ν k.succ) -
        1 / 12 * pairPart (fun j => electron (w j)) ν := rfl
  have h1 (μ : Fin 4) : conjS (lineOne S ν μ) =
      (signs ν * sign μ) • lineOne (fun j => electron (tconj (z j))) ν μ := by
    rw [conjS_lineOne, hSc]
  have h2 (k l : Fin 3) : conjS (lineTwo S ν k.succ l.succ) =
      signs ν • lineTwo (fun j => electron (tconj (z j))) ν k.succ l.succ := by
    rw [conjS_lineTwo, hSc]
  rw [e, e, ← hS]
  simp only [map_sub, map_mul, map_sum, pairPart, ← trace_conjS, conjS_mul, conjS_rest, h1, h2,
    conjS_gammaE, sign_succ, mul_one, one_smul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    ← Finset.mul_sum]
  simp only [sign, map_div₀, map_neg, map_one, map_ofNat, conj_I, ite_true]
  ring

/-! ### The loop -/

theorem ringWord_conjS (H S : Fin 4 → Spin) :
    ringWord (fun j => conjS (H j)) (fun j => conjS (S j)) = conj (ringWord H S) := by
  simp only [ringWord, ← trace_conjS, conjS_mul]

theorem ringWord_smul_smul (c d : Fin 4 → ℂ) (H S : Fin 4 → Spin) :
    ringWord (fun j => c j • H j) (fun j => d j • S j) =
      (∏ j, c j) * (∏ j, d j) * ringWord H S := by
  simp only [ringWord, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Fin.prod_univ_four]
  ring

/-- The conjugate of a word with gamma matrices at its vertices. -/
theorem conj_ringWord (κ : Fin 4 → Fin 4) (S : Fin 4 → Spin) {d : Fin 4 → ℂ} {T : Fin 4 → Spin}
    (h : ∀ j, conjS (S j) = d j • T j) (hd : ∏ j, d j = 1) :
    conj (ringWord (fun j => gammaE (κ j)) S) =
      signs κ * ringWord (fun j => gammaE (κ j)) T := by
  rw [← ringWord_conjS]
  simp only [conjS_gammaE, h]
  rw [ringWord_smul_smul, hd, mul_one, signs]

theorem conj_ringWord₂ (κ : Fin 4 → Fin 4) {S T : Fin 4 → Spin} (h : ∀ j, conjS (S j) = T j) :
    conj (ringWord₂ (fun j => gammaE (κ j)) S) =
      signs κ * ringWord₂ (fun j => gammaE (κ j)) T := by
  simp only [ringWord₂, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
  refine conj_ringWord κ _ (d := fun l => if l = j then sign ν else if l = i then sign ν else 1)
    (fun l => ?_) ?_
  · by_cases h1 : l = j
    · subst h1; simp [conjS_gammaE]
    · by_cases h2 : l = i
      · subst h2; simp [h1, conjS_gammaE]
      · simp [h1, h2, h]
  · have hs := sign_mul_self ν
    rw [Fin.prod_univ_four]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> exact hs

theorem conj_ringWord₄ (κ : Fin 4 → Fin 4) : conj (ringWord₄ fun j => gammaE (κ j)) =
    signs κ * ringWord₄ fun j => gammaE (κ j) := by
  simp only [ringWord₄, map_sum, map_add, Finset.mul_sum, mul_add]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun τ _ => ?_
  have hν := sign_mul_self ν
  have hτ := sign_mul_self τ
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · refine conj_ringWord κ _ (d := ![sign ν, sign ν, sign τ, sign τ]) (fun l => ?_) ?_
    · fin_cases l <;> simp [conjS_gammaE]
    · simp only [Fin.prod_univ_four]; simp; linear_combination hν * sign τ * sign τ + hτ
  · refine conj_ringWord κ _ (d := ![sign ν, sign τ, sign ν, sign τ]) (fun l => ?_) ?_
    · fin_cases l <;> simp [conjS_gammaE]
    · simp only [Fin.prod_univ_four]; simp; linear_combination hν * sign τ * sign τ + hτ
  · refine conj_ringWord κ _ (d := ![sign ν, sign τ, sign τ, sign ν]) (fun l => ?_) ?_
    · fin_cases l <;> simp [conjS_gammaE]
    · simp only [Fin.prod_univ_four]; simp; linear_combination hν * sign τ * sign τ + hτ

/-- The conjugate of all momenta. -/
def tconjs {n : ℕ} (k : Fin n → Fin 4 → ℂ) : Fin n → Fin 4 → ℂ := fun j => tconj (k j)

theorem ringMom_tconjs (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (j : Fin 4) :
    ringMom o (tconjs k) j = tconj (ringMom o k j) := by
  simp only [ringMom, tconjs, tconj_neg, tconj_sum]

theorem ringMean_tconjs (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    ringMean o (tconjs k) x = tconj (ringMean o k x) := by
  simp only [ringMean, ringMom_tconjs, tconj_sum, tconj_smul]

theorem ringDen_tconjs (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    ringDen o (tconjs k) x = conj (ringDen o k x) := by
  simp [ringDen, ringMom_tconjs, ringMean_tconjs, sqC_tconj]

theorem signs_order (ν : Fin 4 → Fin 4) (σ : Equiv.Perm (Fin 3)) :
    signs (fun j => ν (order σ j)) = signs ν := by
  simp only [signs, Fin.prod_univ_succ (n := 3)]
  congr 1
  exact Equiv.prod_comp σ fun j => sign (ν j.succ)

theorem ringTerm_tconjs (σ : Equiv.Perm (Fin 3)) {k : Fin 4 → Fin 4 → ℂ} (ν : Fin 4 → Fin 4)
    {x : Fin 4 → ℝ} (h : 0 < (ringDen (order σ) k x).re) :
    conj (ringTerm (order σ) k ν x) = signs ν * ringTerm (order σ) (tconjs k) ν x := by
  have hS (j : Fin 4) : conjS (numE 1 (ringMom (order σ) k j - ringMean (order σ) k x)) =
      numE 1 (ringMom (order σ) (tconjs k) j - ringMean (order σ) (tconjs k) x) := by
    rw [conjS_numE, tconj_sub, ringMom_tconjs, ringMean_tconjs]
  have hl : conj (Complex.log (ringDen (order σ) k x)) =
      Complex.log (conj (ringDen (order σ) k x)) := by
    refine (Complex.log_conj _ fun ha => ?_).symm
    have := (Complex.arg_eq_pi_iff.1 ha).1
    linarith
  have h0 := conj_ringWord (fun j => ν (order σ j)) _ (d := fun _ => 1)
    (fun j => (hS j).trans (one_smul _ _).symm) (by simp)
  have h2 := conj_ringWord₂ (fun j => ν (order σ j)) hS
  have h4 := conj_ringWord₄ fun j => ν (order σ j)
  rw [signs_order] at h0 h2 h4
  simp only [ringTerm, map_sub, map_add, map_div₀, map_mul, map_pow, h0, h2, h4, hl,
    ← ringDen_tconjs, map_ofNat]
  ring

theorem box_tconjs {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (ν : Fin 4 → Fin 4) :
    conj (box k ν) = signs ν * box (tconjs k) ν := by
  have h0 : tconjs (0 : Fin 4 → Fin 4 → ℂ) = 0 := by funext j; exact tconj_zero
  rw [box, box, ← integral_conj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_simplex fun x hx => ?_
  simp only [map_sum, map_sub, Finset.mul_sum, mul_sub]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ringTerm_tconjs σ ν (h.ringDen_pos σ hx), ringTerm_tconjs σ ν (wide_zero.ringDen_pos σ hx),
    h0]

/-! ### The integrand -/

theorem photon_tconjs (z : Fin 3 → Fin 4 → ℂ) : photon (tconjs z) = tconjs (photon z) := by
  funext j
  fin_cases j
  · rfl
  · exact (tconj_sub _ _).symm
  · exact (tconj_sub _ _).symm
  · exact (tconj_neg _).symm

theorem photonReg_conj (μ Λ : ℝ) (s : ℂ) : photonReg μ Λ (conj s) = conj (photonReg μ Λ s) := by
  simp [photonReg]

theorem kernelReg_tconjs (μ Λ : ℝ) {M : ℝ} {z : Fin 3 → Fin 4 → ℂ}
    (h : Wide (((M⁻¹ : ℝ) : ℂ) • photon z)) :
    kernelReg μ Λ M (tconjs z) = conj (kernelReg μ Λ M z) := by
  have hk : ((M⁻¹ : ℝ) : ℂ) • photon (tconjs z) = tconjs (((M⁻¹ : ℝ) : ℂ) • photon z) := by
    rw [photon_tconjs]
    funext j
    exact (tconj_smul _ _).symm
  rw [kernelReg, kernelReg, hk]
  simp only [map_mul, map_prod, map_sum, photon_tconjs, lineProj_tconj, box_tconjs h]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← photonReg_conj, ← sqC_tconj]; rfl
  · refine Finset.sum_congr rfl fun ν _ => ?_
    have := signs_mul_self ν
    change lineProj (fun j => tconj (z j)) ν * _ = _
    linear_combination (-(lineProj (fun j => tconj (z j)) ν *
      box (tconjs (((M⁻¹ : ℝ) : ℂ) • photon z)) ν)) * this

/-- The reflection of the three energies. -/
def reflect (a : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  fun j μ => (if μ = 0 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ) (a j μ)

theorem reflect_reflect (a : Fin 3 → Fin 4 → ℝ) : reflect (reflect a) = a := by
  funext j μ
  by_cases h : μ = 0 <;> simp [reflect, h]

theorem measurePreserving_reflect : MeasurePreserving reflect := by
  refine volume_preserving_pi fun _ : Fin 3 => volume_preserving_pi fun μ : Fin 4 => ?_
  by_cases h : μ = 0
  · simpa [h] using Measure.measurePreserving_neg (volume : Measure ℝ)
  · rw [ite_eq_right h]
    exact MeasurePreserving.id (volume : Measure ℝ)

/-- The reflection as a measurable equivalence. -/
def reflectEquiv : (Fin 3 → Fin 4 → ℝ) ≃ᵐ (Fin 3 → Fin 4 → ℝ) where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect
  measurable_toFun := measurePreserving_reflect.measurable
  measurable_invFun := measurePreserving_reflect.measurable

theorem path_reflect (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) :
    path (reflect a j) = tconj (path (a j)) := by
  have h0 : reflect a j 0 = -a j 0 := by simp [reflect]
  have h1 (k : Fin 3) : reflect a j k.succ = a j k.succ := by simp [reflect, Fin.succ_ne_zero]
  have hs : shift (reflect a j) = shift (a j) := by simp only [shift, spaceNorm, h1]
  funext μ
  refine Fin.cases ?_ (fun k => ?_) μ
  · rw [path_zero, h0, hs, tconj, path_zero]
    simp [sign]
    ring
  · rw [path_succ, h1, tconj, path_succ, sign_succ]
    simp

/-- **The integral is real**: the reflection of the three energies conjugates the integrand. -/
theorem integral_kernelReg_im (μ Λ : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    ∫ a : Fin 3 → Fin 4 → ℝ, (kernelReg μ Λ M fun j => path (a j)).im = 0 := by
  have h (a : Fin 3 → Fin 4 → ℝ) : (kernelReg μ Λ M fun j => path (reflect a j)).im =
      -(kernelReg μ Λ M fun j => path (a j)).im := by
    have hw : Wide (((M⁻¹ : ℝ) : ℂ) • photon fun j => path (a j)) :=
      (tame_path a).wide.smul (by positivity) (inv_le_one_of_one_le₀ hM)
    rw [← conj_im, ← kernelReg_tconjs μ Λ hw]
    simp only [path_reflect]
    rfl
  have h1 := measurePreserving_reflect.integral_comp reflectEquiv.measurableEmbedding
    fun a : Fin 3 → Fin 4 → ℝ => (kernelReg μ Λ M fun j => path (a j)).im
  simp only [h, integral_neg] at h1
  linarith

end QED.FourLoop.InnerLight

end
