/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussExist

/-!
# A mass in one line

If the squared mass of one line grows by `T`, the function `gauss` gets the factor `exp (-T y)`,
where `y` is the parameter of this line. The inserted powers of the old denominator `D` of the line
are then powers of `D' - T`, with the new denominator `D'`.

* `F3cJet.insPow_exp`: the binomial formula for the iterated derivatives;
* `GaussForm.dens_shift`: the same for the density of a label;
* `GaussForm.hasVal_shift`: the density of a label times `exp (-T y)` has as value a combination of
  values of labels with the new mass.
-/

@[expose] public section

open Set QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.DilVal

namespace QED.DimReg.F3cJet

variable {K : ℕ} {Ω : Set (Fin K → ℝ)} {f : (Fin K → ℝ) → ℂ}

/-- The factor `exp (-T y_q)`. -/
noncomputable def expFac (q : Fin K) (T : ℝ) (y : Fin K → ℝ) : ℂ := (Real.exp (-(T * y q)) : ℂ)

theorem smooth_expFac_mul (h : Smooth Ω f) (q : Fin K) (T : ℝ) :
    Smooth Ω fun y => expFac q T y * f y := by
  refine ⟨h.isOpen, ContDiffOn.mul (ContDiff.contDiffOn ?_) h.contDiffOn⟩
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp ((contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) q).contDiff).neg))

/-- One derivative and the factor. -/
theorem expFac_mul_ins (h : Smooth Ω f) (q : Fin K) (T : ℝ) (a : Fin K) {y : Fin K → ℝ}
    (hy : y ∈ Ω) : expFac q T y * ins a f y = ins a (fun y => expFac q T y * f y) y -
      (if a = q then (T : ℂ) else 0) * (expFac q T y * f y) := by
  have h1 := hasDerivAt_comp_update (h.differentiableAt hy).hasFDerivAt a
  have h2 : HasDerivAt (fun r => expFac q T (Function.update y a r))
      (-(if a = q then (T : ℂ) else 0) * expFac q T y) (y a) := by
    split_ifs with ha
    · subst ha
      have h3 := ((((hasDerivAt_id' (y a)).const_mul T).neg).exp).ofReal_comp
      refine (h3.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
      · simp [expFac]
      · simp only [expFac, Pi.neg_apply]
        push_cast
        ring
    · have h3 : (fun r => expFac q T (Function.update y a r)) = fun _ => expFac q T y := by
        funext r
        rw [expFac, Function.update_of_ne (Ne.symm ha), expFac]
      rw [h3]
      simpa using hasDerivAt_const (y a) (expFac q T y)
  have h3 := h2.mul h1
  rw [Function.update_eq_self] at h3
  have h4 : ins a (fun y => expFac q T y * f y) y =
      -(-(if a = q then (T : ℂ) else 0) * expFac q T y * f y +
        expFac q T y * fderiv ℝ f y (Pi.single a 1)) := by
    rw [ins]
    exact congrArg _ h3.deriv
  rw [h4, h.ins_eq a hy]
  ring

/-- The derivative of a finite combination. -/
theorem ins_sum {ι : Type*} (S : Finset ι) {F : ι → (Fin K → ℝ) → ℂ} (c : ι → ℂ)
    (hF : ∀ i ∈ S, Smooth Ω (F i)) (a : Fin K) {y : Fin K → ℝ} (hy : y ∈ Ω) :
    ins a (fun y => ∑ i ∈ S, c i * F i y) y = ∑ i ∈ S, c i * ins a (F i) y := by
  have h1 := HasDerivAt.fun_sum fun i (hi : i ∈ S) =>
    (hasDerivAt_comp_update ((hF i hi).differentiableAt hy).hasFDerivAt a).const_mul (c i)
  rw [ins, h1.deriv, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [(hF i hi).ins_eq a hy, mul_neg]

/-- Pascal's rule under a sum. -/
theorem sum_choose_succ (t : ℂ) (G : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℂ) * t ^ (m + 1 - j) * G j =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * t ^ (m - j) * G (j + 1) +
        t * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * t ^ (m - j) * G j := by
  have h1 : t * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * t ^ (m - j) * G j =
      ∑ j ∈ Finset.range (m + 2), (m.choose j : ℂ) * t ^ (m + 1 - j) * G j := by
    rw [Finset.sum_range_succ _ (m + 1), Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
      add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), pow_succ]
    ring
  rw [h1, Finset.sum_range_succ', Finset.sum_range_succ' _ (m + 1), ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
    push_cast
    ring
  · simp

/-- **The binomial formula**: the powers of the old denominator are powers of the new one
minus `T`. -/
theorem insPow_exp (h : Smooth Ω f) (q : Fin K) (T : ℝ) (k : Fin K → ℕ) :
    ∀ y ∈ Ω, expFac q T y * insPow k f y = ∑ j ∈ Finset.range (k q + 1),
      ((k q).choose j : ℂ) * (-T) ^ (k q - j) *
        insPow (Function.update k q j) (fun y => expFac q T y * f y) y := by
  classical
  have hs := smooth_expFac_mul h q T
  induction k using jet_nat_induction with
  | h0 =>
    intro y _
    have h1 : Function.update (0 : Fin K → ℕ) q 0 = 0 := Function.update_eq_self q 0
    simp [h1, insPow_zero]
  | h1 k a ih =>
    intro y hy
    rw [← h.ins_insPow k a hy, expFac_mul_ins (h.insPow k) q T a hy, Smooth.ins_congr h.isOpen
      (fun y hy => ih y hy) a hy, ih y hy, ins_sum _ _ (fun j _ => hs.insPow _) a hy]
    simp only [hs.ins_insPow _ a hy]
    by_cases ha : a = q
    · subst ha
      have h1 (j : ℕ) : Function.update k a j + Pi.single a 1 = Function.update k a (j + 1) := by
        funext b
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb]
      have h2 (j : ℕ) : Function.update (k + Pi.single a 1) a j = Function.update k a j := by
        funext b
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb]
      have h3 := sum_choose_succ (-T) (fun j => insPow (Function.update k a j)
        (fun y => expFac a T y * f y) y) (k a)
      simp only [h1, h2, ite_true, Pi.add_apply, Pi.single_eq_same]
      rw [h3]
      ring
    · have h1 (j : ℕ) : Function.update (k + Pi.single a 1) q j =
          Function.update k q j + Pi.single a 1 := by
        funext b
        by_cases hb : b = q
        · subst hb; simp [Ne.symm ha]
        · simp [hb]
      simp [h1, ha, Ne.symm ha]

end QED.DimReg.F3cJet

namespace QED.DimReg.GaussForm

open QED.DimReg.F3cJet

variable {L K N : ℕ} {E E' : GaussForm L K} {g : Fin N ↪ Fin K} {d s T : ℝ} {q : Fin K}

/-- **`E'` is `E` with the squared mass of the variable `q` raised by `T`.** -/
structure Heavier (E E' : GaussForm L K) (q : Fin K) (T : ℝ) : Prop where
  B : ∀ h, E'.B h = E.B h
  m : ∀ h, E'.m h = E.m h + if h = q then T else 0

theorem Heavier.gauss_eq (H : Heavier E E' q T) (d s : ℝ) (y : Fin K → ℝ) :
    (E'.gauss d s y : ℂ) = expFac q T y * E.gauss d s y := by
  classical
  have h1 : E'.Q y = E.Q y := Finset.sum_congr rfl fun h _ => by rw [H.B h]
  have h2 : ∑ h, y h * E'.m h = ∑ h, y h * E.m h + T * y q := by
    simp [H.m, mul_add, Finset.sum_add_distrib, mul_comm T]
  rw [gauss, gauss, h1, h2, expFac, ← Complex.ofReal_mul, neg_add, add_sub_right_comm,
    Real.exp_add]
  congr 1
  ring

/-- The label with the power of the variable `q` such that the order `j` of the derivative lifts
it to the same power. -/
def shiftLab (n : Fin K → ℤ) (k : Fin K → ℕ) (q : Fin K) (j : ℕ) : Fin K → ℤ :=
  Function.update n q (n q + k q - j)

theorem lift_shift {n : Fin K → ℤ} {k : Fin K → ℕ} (hk : Lift g n k) (q : Fin K) (j : ℕ) :
    Lift g (shiftLab n k q j) (Function.update k q j) := by
  refine ⟨fun i => ?_, fun b hb => ?_⟩
  · by_cases h : g i = q
    · have := hk.one_le i
      subst h
      simpa [shiftLab] using this
    · simpa [shiftLab, h] using hk.one_le i
  · by_cases h : b = q
    · have := hk.off b hb
      subst h
      simpa [shiftLab] using this
    · simpa [shiftLab, h] using hk.off b hb

/-- **The density with the factor `exp (-T x)`**, for the parameter `x` of a line. -/
theorem dens_shift (H : Heavier E E' q T) {n : Fin K → ℤ} {k : Fin K → ℕ} {x : Fin N → ℝ}
    (hx : mellinZeroExtend g x ∈ E.dom) :
    expFac q T (mellinZeroExtend g x) * E.dens g d s n k x = ∑ j ∈ Finset.range (k q + 1),
      ((k q).choose j : ℂ) * (-T) ^ (k q - j) *
        E'.dens g d s (shiftLab n k q j) (Function.update k q j) x := by
  have h1 := insPow_exp (E.smooth_gauss d s) q T k _ hx
  have h2 : (fun y => (E'.gauss d s y : ℂ)) = fun y => expFac q T y * E.gauss d s y :=
    funext fun y => H.gauss_eq d s y
  have h3 (j : ℕ) (i : Fin N) : (shiftLab n k q j (g i) + (Function.update k q j (g i) : ℕ) : ℤ) =
      n (g i) + k (g i) := by
    by_cases h : g i = q
    · subst h; simp [shiftLab]
    · simp [shiftLab, h]
  have h4 (j : ℕ) (i : Fin N) : (shiftLab n k q j (g i) + (Function.update k q j (g i) : ℕ) : ℂ) =
      n (g i) + k (g i) := by exact_mod_cast congrArg (Int.cast (R := ℂ)) (h3 j i)
  simp only [dens, h2, h3, h4]
  rw [mul_left_comm, h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The value which belongs to a label after the change of the mass. -/
noncomputable def shiftVal (E' : GaussForm L K) (g : Fin N ↪ Fin K) (d s T : ℝ) (q : Fin K)
    (n : Fin K → ℤ) (k : Fin K → ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k q + 1), ((k q).choose j : ℂ) * (-T) ^ (k q - j) *
    E'.val g d s (shiftLab n k q j)

/-- **The density of a label times `exp (-T x)`** has as value a combination of the values of labels
with the new mass. Nothing is assumed about the values with the old mass. -/
theorem hasVal_shift (H : Heavier E E' q T) (hv : E'.Valued g d s) {n : Fin K → ℤ}
    {k : Fin K → ℕ} (hk : Lift g n k)
    (hx : ∀ x ∈ orth (Fin N), mellinZeroExtend g x ∈ E.dom) :
    HasVal (fun x => expFac q T (mellinZeroExtend g x) * E.dens g d s n k x)
      (E'.shiftVal g d s T q n k) := by
  refine (HasVal.finset_sum _ fun j _ => ((hv.isVal (n := shiftLab n k q j) fun b hb => ?_)
    _ (lift_shift hk q j)).const_mul _).congr fun x h => (dens_shift H (hx x h)).symm
  have := (lift_shift hk q j).off b hb
  omega

end QED.DimReg.GaussForm

end
