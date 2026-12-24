/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SchwingerJet

/-!
# The Schwinger density of a label and its average over the dilations

`Split.Jet.dens n ν d` is the density of the label `n` lifted to the powers `ν`: the iterated
derivative of `U ^ (-d/2) exp (-Φ/U)` of the orders `ν - n`, times `∏ xᵢ ^ (νᵢ - 1) / Γ(νᵢ)`.
`integral_wt_dens`: its average over the dilations is `Γ(d/2)` times the Lee–Pomeransky integrand
`Split.Jet.lpDens` of the same label.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.DilVal

namespace QED.DimReg.F3cJet

/-- Equality up to a constant on an open set passes to the iterated derivatives. -/
theorem insPow_congr {K : ℕ} {Ω : Set (Fin K → ℝ)} (hΩ : IsOpen Ω) (c : ℂ)
    {f g : (Fin K → ℝ) → ℂ} (h : ∀ y ∈ Ω, f y = c * g y) (k : Fin K → ℕ) :
    ∀ y ∈ Ω, insPow k f y = c * insPow k g y := by
  refine insPow_induction (ι := Bool) (f := fun b => bif b then g else f)
    (p := fun _ f => ∀ y ∈ Ω, f false y = c * f true y) (fun _ i f hf y hy => ?_) h k
  have h1 : Filter.Tendsto (Function.update y i) (nhds (y i)) (nhds y) := by
    simpa using (continuous_const.update i continuous_id :
      Continuous (Function.update y i)).tendsto (y i)
  have h2 := (h1.eventually (hΩ.mem_nhds hy)).mono fun r hr => hf _ hr
  change -_root_.deriv _ _ = c * -_root_.deriv _ _
  rw [Filter.EventuallyEq.deriv_eq h2, deriv_const_mul_field, mul_neg]

end QED.DimReg.F3cJet

namespace QED.DimReg.LineCont.FacetFamily.Split.Jet

open QED.DimReg.F3cJet

variable {N : ℕ} {F : FacetFamily N} {S : F.Split} {K : ℕ} (T : S.Jet K)

/-- The powers `ν` on the face, and `0` off it. -/
noncomputable def pow (ν : Fin N → ℤ) : Fin K → ℤ := Function.extend T.g ν 0

/-- The orders of the derivatives that lift the label `n` to the powers `ν`. -/
noncomputable def ord (n : Fin K → ℤ) (ν : Fin N → ℤ) (b : Fin K) : ℕ := (T.pow ν b - n b).toNat

/-- The factor `U ^ (-d/2) exp (-Φ/U)` in all the variables. -/
noncomputable def gauss (d : ℝ) (y : Fin K → ℝ) : ℂ := (ZPoly.eval T.U y : ℂ) ^ (-(d : ℂ) / 2) *
  (Real.exp (-(ZPoly.eval T.Φ y / ZPoly.eval T.U y)) : ℂ)

/-- **The density of the label `n`, lifted to the powers `ν`.** -/
noncomputable def dens (n : Fin K → ℤ) (ν : Fin N → ℤ) (d : ℝ) (x : Fin N → ℝ) : ℂ :=
  (∏ i, (x i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) *
    insPow (T.ord n ν) (T.gauss d) (mellinZeroExtend T.g x)

/-- The Lee–Pomeransky integrand of the label `n`, lifted to the powers `ν`. -/
noncomputable def lpDens (n : Fin K → ℤ) (ν : Fin N → ℤ) (d : ℝ) (x : Fin N → ℝ) : ℂ :=
  (∏ i, (x i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) * ((-1) ^ (∑ b, T.ord n ν b) *
    jetEv T.jet.P (d / 2) (fun b => (mellinZeroExtend T.g x b : ℂ)) (jetPow T.jet.P (T.ord n ν) 1))

/-- A lift: the powers are positive and not below the label. -/
structure Lift (n : Fin K → ℤ) (ν : Fin N → ℤ) : Prop where
  one_le : ∀ i, 1 ≤ ν i
  le : ∀ b, n b ≤ T.pow ν b

/-- The slack `L_p d/2 - Σ n` of a label. -/
noncomputable def s (_ : S.Jet K) (n : Fin K → ℤ) (d : ℝ) : ℝ := F.Lp * (d / 2) - ∑ b, (n b : ℝ)

theorem pow_face (ν : Fin N → ℤ) (i : Fin N) : T.pow ν (T.g i) = ν i :=
  T.g.injective.extend_apply ..

theorem pow_off (ν : Fin N → ℤ) {b : Fin K} (hb : b ∉ range T.g) : T.pow ν b = 0 :=
  Function.extend_apply' _ _ _ hb

theorem face_mem_dom {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) : mellinZeroExtend T.g x ∈ T.dom := by
  have h1 := S.U_pos hx
  have h2 := S.Φ_nonneg hx
  simp only [dom, mem_ofPred_eq, T.faceU, T.faceΦ]
  exact ⟨h1, by linarith⟩

variable {T}

theorem Lift.sum_ord {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) :
    ((∑ b, T.ord n ν b : ℕ) : ℤ) = ∑ i, ν i - ∑ b, n b := by
  have h1 : ∑ i, ν i = ∑ b, T.pow ν b := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map T.g)) (fun b _ hb =>
      T.pow_off ν (by simpa using hb)), Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => (T.pow_face ν i).symm
  rw [h1, ← Finset.sum_sub_distrib, Nat.cast_sum]
  exact Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (sub_nonneg.2 (h.le b))

theorem eval_smul_of_deg (P : ZPoly) (m : ℕ) (h : ∀ t ∈ P, ∑ b : Fin K, t.1.getD b 0 = m) (t : ℝ)
    (y : Fin K → ℝ) : ZPoly.eval P (t • y) = t ^ m * ZPoly.eval P y := by
  induction P with
  | nil => simp [ZPoly.eval]
  | cons a P ih =>
    simp only [ZPoly.eval_cons, ih fun t ht => h t (List.mem_cons_of_mem _ ht), mono,
      Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      h a List.mem_cons_self]
    ring

theorem extend_smul (t : ℝ) (x : Fin N → ℝ) :
    mellinZeroExtend T.g (fun i => t ^ (1 : ℤ) * x i) = t • mellinZeroExtend T.g x := by
  funext b
  by_cases hb : b ∈ range T.g
  · obtain ⟨i, rfl⟩ := hb
    simp [mellinZeroExtend_apply]
  · simp [mellinZeroExtend_off _ _ hb]

/-- The factor after a dilation. -/
theorem insPow_gauss_smul (d : ℝ) (k : Fin K → ℕ) {t : ℝ} (ht : 0 < t) {y : Fin K → ℝ}
    (hy : y ∈ T.dom) : insPow k (T.gauss d) (t • y) = ((t : ℂ) ^ (∑ b, k b))⁻¹ *
      (((t ^ (-(S.l * (d / 2))) : ℝ) : ℂ) * insPow k (T.gaussO d (some t)) y) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ ht'), ← insPow_smul]
  refine insPow_congr T.isOpen_dom _ (fun y hy => ?_) k y hy
  have hu := hy.1
  rw [gauss, gaussO, gaussT, eval_smul_of_deg _ _ T.degU, eval_smul_of_deg _ _ T.degΦ,
    show -(d : ℂ) / 2 = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow hu.le,
    Real.mul_rpow (by positivity) hu.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    show t ^ (S.l + 1) * ZPoly.eval T.Φ y / (t ^ ((S.l : ℕ) : ℝ) * ZPoly.eval T.U y) =
      t * ZPoly.eval T.Φ y / ZPoly.eval T.U y by rw [Real.rpow_natCast]; field_simp; ring]
  push_cast
  ring_nf

/-- The density under the weight and the dilations. -/
theorem wt_dil_dens {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (d : ℝ) {t : ℝ} (ht : 0 < t)
    {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    (wt (T.s n d) t : ℂ) * dil (fun _ : Fin N => 1) t (T.dens n ν d) x =
      (∏ i, (x i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) *
        (((t ^ (d / 2 - 1) * Real.exp (-t) : ℝ) : ℂ) *
          insPow (T.ord n ν) (T.gaussO d (some t)) (mellinZeroExtend T.g x)) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have h1 : t ^ (d / 2 - 1) = t ^ (T.s n d - 1) * t ^ (∑ _i : Fin N, (1 : ℤ)) *
      t ^ (∑ i, (ν i - 1)) * (t ^ (∑ b, T.ord n ν b))⁻¹ * t ^ (-(S.l * (d / 2))) := by
    have h2 : ((∑ b, T.ord n ν b : ℕ) : ℝ) = ∑ i, (ν i : ℝ) - ∑ b, (n b : ℝ) := by
      exact_mod_cast h.sum_ord
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_neg ht.le,
      ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht, h2]
    congr 1
    simp only [s, S.Lp_eq]
    push_cast
    rw [Finset.sum_sub_distrib]
    ring
  rw [h1, dil, dens, T.extend_smul, insPow_gauss_smul d _ ht (T.face_mem_dom hx), wt]
  simp only [zpow_one, Complex.ofReal_mul, mul_zpow, mul_assoc, Finset.prod_mul_distrib,
    prod_zpow_eq ht']
  push_cast
  ring

/-- The derivatives of `Γ(d/2) (U + Φ) ^ (-d/2)` by symbols. -/
theorem insPow_none (d : ℝ) (k : Fin K → ℕ) {y : Fin K → ℝ} (hy : y ∈ T.dom) :
    insPow k (T.gaussO d none) y = Real.Gamma (d / 2) * ((-1) ^ (∑ b, k b) *
      jetEv T.jet.P (d / 2) (fun b => (y b : ℂ)) (jetPow T.jet.P k 1)) := by
  have hP (y : Fin K → ℝ) : MvPolynomial.eval (fun b => (y b : ℂ)) T.jet.P =
      ((ZPoly.eval T.U y + ZPoly.eval T.Φ y : ℝ) : ℂ) := by
    rw [← ZPoly.eval_append]; exact jetPoly_eval _ y
  refine insPow_induction (ι := Unit) (f := fun _ => T.gaussO d none) (p := fun m f => ∀ y ∈ T.dom,
    f () y = Real.Gamma (d / 2) * ((-1) ^ (∑ b, m b) * jetEv T.jet.P (d / 2) (fun b => (y b : ℂ))
      (jetPow T.jet.P m 1))) (fun m i f hf y hy => ?_) (fun y hy => ?_) k y hy
  · have h1 : Filter.Tendsto (Function.update y i) (nhds (y i)) (nhds y) := by
      simpa using (continuous_const.update i continuous_id :
        Continuous (Function.update y i)).tendsto (y i)
    have h2 (r : ℝ) : (fun b => (Function.update y i r b : ℂ)) =
        Function.update (fun b => (y b : ℂ)) i (r : ℂ) := by
      funext b; by_cases hb : b = i <;> simp [hb]
    have h3 := (hasDerivAt_jetEv T.jet.P (d / 2) (y := fun b => (y b : ℂ))
      (by rw [hP]; exact Complex.ofReal_mem_slitPlane.2 hy.2) i (jetPow T.jet.P m 1)).comp_ofReal
    have h4 := (h1.eventually (T.isOpen_dom.mem_nhds hy)).mono fun r hr => hf _ hr
    change -_root_.deriv _ _ = _
    rw [Filter.EventuallyEq.deriv_eq h4]
    simp only [h2, deriv_const_mul_field, h3.deriv, jetPow_single_add, Pi.add_apply,
      Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true, pow_succ]
    ring
  · simp [gaussO, jetEv_one, hP]

/-- **The average over the dilations of the density is the Lee–Pomeransky integrand**, with the
integrability that this needs. -/
theorem integral_wt_dens {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) {d : ℝ} (h0 : 0 < d)
    {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    IntegrableOn (fun t => (wt (T.s n d) t : ℂ) * dil (fun _ : Fin N => 1) t (T.dens n ν d) x)
      (Ioi 0) ∧ ∫ t in Ioi 0, (wt (T.s n d) t : ℂ) * dil (fun _ : Fin N => 1) t (T.dens n ν d) x =
        Real.Gamma (d / 2) * T.lpDens n ν d x := by
  have hy := T.face_mem_dom hx
  obtain ⟨f, h1, h2⟩ := T.exists_rep h0 (T.ord n ν)
  have h3 := h1.integral h0 hy
  have h4 := fun t (ht : t ∈ Ioi (0 : ℝ)) => (wt_dil_dens h d ht hx).trans (by
    rw [h2 _ _ hy, ← Complex.ofReal_mul])
  refine ⟨IntegrableOn.congr_fun (h3.1.ofReal.const_mul _) (fun t ht => (h4 t ht).symm)
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h4, integral_const_mul, integral_complex_ofReal, h3.2,
    ← h2 none _ hy, insPow_none d _ hy, lpDens]
  ring

end QED.DimReg.LineCont.FacetFamily.Split.Jet
