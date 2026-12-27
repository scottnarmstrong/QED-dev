/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetConv
import QED.DimReg.Analytic
import QED.DimReg.IBP

/-!
# Facet families with positive real coefficients

The rows of a `FacetFamily`, their validity and their completeness concern only the exponents of
the polynomial. So a facet family `F` and positive real weights `c` on the exponents of `F.G` give
the polynomial `g x = Σ c_α x ^ α` with the same rows. The mass of a photon enters in `c`.

* `WeightFamily.g_le`, `WeightFamily.le_g`: `g` is between two multiples of `F.g`;
* `WeightFamily.lpConvergent_iff`: hence both have the same convergent integrals;
* `WeightFamily.analyticAt_line`: analyticity along lines where all slacks are positive;
* `WeightFamily.facet_relation`: the facet relation with the coefficients `(⟨μ, α⟩ - m) c_α`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt halfPlane zero_mem_halfPlane Irr)

namespace QED.DimReg.LineCont

/-- **A facet family with positive real coefficients.** -/
structure WeightFamily (N : ℕ) where
  /-- The exponents and the rows. -/
  F : FacetFamily N
  /-- The coefficient of an exponent. -/
  c : List ℕ → ℝ
  pos : ∀ t ∈ F.G, 0 < c t.1

namespace WeightFamily

variable {N : ℕ} (W : WeightFamily N)

/-- The polynomial with the real coefficients. -/
noncomputable def g (x : Fin N → ℝ) : ℝ := (W.F.G.map fun t => W.c t.1 * mono t.1 x).sum

theorem mono_pos {x : Fin N → ℝ} (hx : x ∈ posOrthant N) (a : List ℕ) : 0 < mono a x :=
  Finset.prod_pos fun i _ => pow_pos (mem_posOrthant.1 hx i) _

theorem mono_le_g {t : List ℕ × ℕ} (ht : t ∈ W.F.G) {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    W.c t.1 * mono t.1 x ≤ W.g x := by
  refine List.single_le_sum (fun z hz => ?_) _ (List.mem_map.2 ⟨t, ht, rfl⟩)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  exact (mul_pos (W.pos u hu) (mono_pos hx _)).le

theorem g_pos {x : Fin N → ℝ} (hx : x ∈ posOrthant N) : 0 < W.g x := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ W.F.ne_nil
  exact (mul_pos (W.pos t ht) (mono_pos hx _)).trans_le (W.mono_le_g ht hx)

theorem measurable_g : Measurable W.g := by
  have h : Continuous W.g := by
    unfold g
    refine continuous_list_sum _ fun t _ => continuous_const.mul ?_
    exact continuous_finsetProd _ fun i _ => (continuous_apply i).pow _
  exact h.measurable

theorem g_le {C : ℝ} (hC : ∀ t ∈ W.F.G, W.c t.1 ≤ C * t.2) {x : Fin N → ℝ}
    (hx : x ∈ posOrthant N) : W.g x ≤ C * W.F.g x := by
  rw [g, FacetFamily.g, NPoly.eval, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun t ht => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC t ht) (mono_pos hx _).le

theorem le_g {δ : ℝ} (hδ : ∀ t ∈ W.F.G, δ * t.2 ≤ W.c t.1) {x : Fin N → ℝ}
    (hx : x ∈ posOrthant N) : δ * W.F.g x ≤ W.g x := by
  rw [g, FacetFamily.g, NPoly.eval, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun t ht => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hδ t ht) (mono_pos hx _).le

/-- Two positive numbers that bound the ratios of the coefficients. -/
theorem exists_bounds : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    (∀ t ∈ W.F.G, δ * t.2 ≤ W.c t.1) ∧ ∀ t ∈ W.F.G, W.c t.1 ≤ C * t.2 := by
  have h : ∀ L : NPoly, (∀ t ∈ L, 0 < W.c t.1 ∧ 1 ≤ t.2) → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      (∀ t ∈ L, δ * t.2 ≤ W.c t.1) ∧ ∀ t ∈ L, W.c t.1 ≤ C * t.2 := fun L => by
    induction L with
    | nil => exact fun _ => ⟨1, 1, one_pos, one_pos, by simp, by simp⟩
    | cons t L ih =>
      intro hL
      obtain ⟨δ, C, h1, h2, h3, h4⟩ := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
      obtain ⟨hc, ht⟩ := hL t List.mem_cons_self
      have ht' : (0 : ℝ) < t.2 := by exact_mod_cast ht
      refine ⟨min δ (W.c t.1 / t.2), max C (W.c t.1 / t.2), lt_min h1 (div_pos hc ht'),
        lt_max_of_lt_left h2, fun s hs => ?_, fun s hs => ?_⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ht'.le).trans_eq
            (div_mul_cancel₀ _ ht'.ne')
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (h3 s hs)
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact (div_mul_cancel₀ _ ht'.ne').symm.trans_le
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ht'.le)
        · exact (h4 s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  exact h _ fun t ht => ⟨W.pos t ht, W.F.coeff_pos t ht⟩

/-- For `0 < δ g₀ ≤ g ≤ C g₀` a real power of `g` is at most a constant times that of `g₀`. -/
theorem rpow_le {g₀ g δ C : ℝ} (h0 : 0 < g₀) (hδ : 0 < δ) (h1 : δ * g₀ ≤ g) (h2 : g ≤ C * g₀)
    (s : ℝ) : g ^ s ≤ (δ ^ s + C ^ s) * g₀ ^ s := by
  have hg : 0 < g := (mul_pos hδ h0).trans_le h1
  have hC : 0 < C := pos_of_mul_pos_left (hg.trans_le h2) h0.le
  rw [add_mul, ← Real.mul_rpow hδ.le h0.le, ← Real.mul_rpow hC.le h0.le]
  rcases le_total 0 s with hs | hs
  · exact (Real.rpow_le_rpow hg.le h2 hs).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (mul_pos hδ h0).le _))
  · exact (Real.rpow_le_rpow_of_nonpos (mul_pos hδ h0) h1 hs).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (mul_pos hC h0).le _))

/-- **Comparison of the integrands**, with a constant that depends only on `δ`, `C` and `re d`. -/
theorem norm_lpIntegrand_le {δ C : ℝ} (hδ : 0 < δ) (h1 : ∀ t ∈ W.F.G, δ * t.2 ≤ W.c t.1)
    (h2 : ∀ t ∈ W.F.G, W.c t.1 ≤ C * t.2) (ν : Fin N → ℂ) (d : ℂ) {x : Fin N → ℝ}
    (hx : x ∈ posOrthant N) : ‖lpIntegrand W.g ν d x‖ ≤
      (δ ^ (-(d.re / 2)) + C ^ (-(d.re / 2))) * ‖lpIntegrand W.F.g ν d x‖ := by
  rw [norm_lpIntegrand _ _ _ hx (W.g_pos hx), norm_lpIntegrand _ _ _ hx (W.F.g_pos hx),
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left
    (rpow_le (W.F.g_pos hx) hδ (W.le_g h1 hx) (W.g_le h2 hx) _) ?_
  exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mem_posOrthant.1 hx i).le _

/-- **The convergent integrals** of the family `F` converge with the weights. -/
theorem lpConvergent {ν : Fin N → ℂ} {d : ℂ} (h : LPConvergent W.F.g ν d) :
    LPConvergent W.g ν d := by
  obtain ⟨δ, C, hδ, -, h1, h2⟩ := W.exists_bounds
  refine Integrable.mono' (h.norm.const_mul (δ ^ (-(d.re / 2)) + C ^ (-(d.re / 2))))
    (measurable_lpIntegrand W.measurable_g _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant N)] with x hx
  exact W.norm_lpIntegrand_le hδ h1 h2 ν d hx

/-- The weights do not change which integrals converge. -/
theorem lpConvergent_iff {ν : Fin N → ℂ} {d : ℂ} :
    LPConvergent W.g ν d ↔ LPConvergent W.F.g ν d := by
  refine ⟨fun h => ?_, W.lpConvergent⟩
  obtain ⟨δ, C, hδ, hC, h1, h2⟩ := W.exists_bounds
  refine Integrable.mono' (h.norm.const_mul (C⁻¹ ^ (-(d.re / 2)) + δ⁻¹ ^ (-(d.re / 2))))
    (measurable_lpIntegrand W.F.measurable_g _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant N)] with x hx
  rw [norm_lpIntegrand _ _ _ hx (W.g_pos hx), norm_lpIntegrand _ _ _ hx (W.F.g_pos hx),
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left (rpow_le (W.g_pos hx) (inv_pos.2 hC) ?_ ?_ _) ?_
  · rw [inv_mul_le_iff₀ hC]; exact W.g_le h2 hx
  · rw [le_inv_mul_iff₀ hδ]; exact W.le_g h1 hx
  · exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mem_posOrthant.1 hx i).le _

theorem convergent_shift {ν : Fin N → ℂ} {d : ℂ} (h0 : LPConvergent W.g ν d)
    {t : List ℕ × ℕ} (ht : t ∈ W.F.G) : LPConvergent W.g (natShift ν (expFn N t.1)) (d + 2) :=
  W.lpConvergent (W.F.convergent_shift (W.lpConvergent_iff.1 h0) ht)

/-- On a line the integrand is the integrand at `λ = 0` times `exp (λ φ)` with `φ` real. -/
theorem lpIntegrand_line (v : Fin N → ℕ) (k : ℕ) (n : Fin N → ℤ) (d l : ℂ) {x : Fin N → ℝ}
    (hx : x ∈ posOrthant N) : lpIntegrand W.g (lineNu v n l) (lineD k d l) x =
      lpIntegrand W.g (fun i => (n i : ℂ)) d x *
        exp (l * ((∑ i, v i * Real.log (x i) - k * Real.log (W.g x) : ℝ) : ℂ)) := by
  have hx' := mem_posOrthant.1 hx
  have hg := W.g_pos hx
  have h1 : ∀ i, (x i : ℂ) ^ (lineNu v n l i - 1) =
      (x i : ℂ) ^ ((n i : ℂ) - 1) * exp (l * (v i * Real.log (x i) : ℝ)) := fun i => by
    have h0 : (x i : ℂ) ≠ 0 := ofReal_ne_zero.2 (hx' i).ne'
    rw [show lineNu v n l i - 1 = ((n i : ℂ) - 1) + v i * l by simp only [lineNu]; ring,
      cpow_add _ _ h0, cpow_def_of_ne_zero h0 (v i * l), ← ofReal_log (hx' i).le]
    congr 2
    push_cast
    ring
  have h2 : (W.g x : ℂ) ^ (-(lineD k d l / 2)) =
      (W.g x : ℂ) ^ (-(d / 2)) * exp (l * (-(k * Real.log (W.g x)) : ℝ)) := by
    have h0 : (W.g x : ℂ) ≠ 0 := ofReal_ne_zero.2 hg.ne'
    rw [show -(lineD k d l / 2) = -(d / 2) + -(k * l) by simp only [lineD]; ring,
      cpow_add _ _ h0, cpow_def_of_ne_zero h0 (-(k * l)), ← ofReal_log hg.le]
    congr 2
    push_cast
    ring
  simp only [lpIntegrand, h1, h2, Finset.prod_mul_distrib, ← exp_sum]
  rw [mul_mul_mul_comm, ← exp_add]
  congr 2
  rw [← Finset.mul_sum, ← mul_add]
  push_cast
  ring

/-- **The integral is analytic along a line** where all slacks have positive real part. -/
theorem analyticAt_line (v : Fin N → ℕ) (k : ℕ) (n : Fin N → ℤ) (d : ℂ) {l₀ : ℂ}
    (h : ∀ u ∈ W.F.U, 0 < (slack u (lineNu v n l₀) (lineD k d l₀)).re) :
    AnalyticAt ℂ (fun l => lpIntegral W.g (lineNu v n l) (lineD k d l)) l₀ := by
  obtain ⟨r, hr, hs⟩ := exists_small W.F.U (fun u => |(rowSlope u v k : ℝ)|) _
    (fun u _ => abs_nonneg _) h
  have hconv : ∀ c : ℝ, |c - l₀.re| ≤ r → LPConvergent W.g (lineNu v n c) (lineD k d c) := by
    refine fun c hc => W.lpConvergent (W.F.lpConvergent_of_slack fun u hu => ?_)
    have h1 := hs u hu
    simp only [slack_line, add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero,
      ofReal_re] at h1 ⊢
    have h2 := neg_abs_le ((rowSlope u v k : ℝ) * (c - l₀.re))
    rw [abs_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hc (abs_nonneg (rowSlope u v k : ℝ))
    linarith [mul_sub (rowSlope u v k : ℝ) c l₀.re]
  let φ : (Fin N → ℝ) → ℝ := fun x => ∑ i, v i * Real.log (x i) - k * Real.log (W.g x)
  have hφ : Measurable φ := (Finset.measurable_fun_sum _ fun i _ =>
    (Real.measurable_log.comp (measurable_pi_apply i)).const_mul _).sub
      ((Real.measurable_log.comp W.measurable_g).const_mul _)
  have hint : ∀ c : ℝ, |c - l₀.re| ≤ r → Integrable (fun x =>
      ‖lpIntegrand W.g (fun i => (n i : ℂ)) d x‖ * Real.exp (c * φ x))
      (volume.restrict (posOrthant N)) := fun c hc =>
    (hconv c hc).norm.congr ((ae_restrict_mem (measurableSet_posOrthant N)).mono fun x hx => by
      dsimp only
      rw [W.lpIntegrand_line v k n d c hx, norm_mul, norm_exp, ← ofReal_mul, ofReal_re])
  have hD := differentiableOn_integral_mul_exp
    (measurable_lpIntegrand W.measurable_g (fun i => (n i : ℂ)) d).aestronglyMeasurable
    hφ.aestronglyMeasurable (hint (l₀.re - r) (by simp [abs_of_pos hr]))
    (hint (l₀.re + r) (by simp [abs_of_pos hr]))
  have hO : IsOpen {s : ℂ | l₀.re - r < s.re ∧ s.re < l₀.re + r} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  refine (hD.analyticAt (hO.mem_nhds ⟨by linarith, by linarith⟩)).congr
    (Eventually.of_forall fun l => ?_)
  exact setIntegral_congr_fun (measurableSet_posOrthant N) fun x hx =>
    (W.lpIntegrand_line v k n d l hx).symm


/-! ### The facet relation -/

/-- A linear functional on real polynomials given by its values on the monomials. -/
noncomputable def evLin (f : (Fin N →₀ ℕ) → ℂ) : MvPolynomial (Fin N) ℝ →ₗ[ℝ] ℂ :=
  (MvPolynomial.basisMonomials (Fin N) ℝ).constr ℝ f

theorem evLin_monomial (f : (Fin N →₀ ℕ) → ℂ) (α : Fin N →₀ ℕ) (r : ℝ) :
    evLin f (MvPolynomial.monomial α r) = r * f α := by
  have h := (MvPolynomial.basisMonomials (Fin N) ℝ).constr_basis ℝ f α
  rw [MvPolynomial.coe_basisMonomials] at h
  rw [show (MvPolynomial.monomial α r : MvPolynomial (Fin N) ℝ) =
      r • MvPolynomial.monomial α 1 by simp [MvPolynomial.smul_monomial], map_smul,
    Complex.real_smul]
  exact congrArg ((r : ℂ) * ·) h

theorem evLin_apply (f : (Fin N →₀ ℕ) → ℂ) (Q : MvPolynomial (Fin N) ℝ) :
    evLin f Q = ∑ α ∈ Q.support, (Q.coeff α : ℂ) * f α := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff Q]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => evLin_monomial f α _

/-- The exponent of a term as a finitely supported function. -/
noncomputable def expF (N : ℕ) (a : List ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (expFn N a)

theorem shiftExp_expF (ν : Fin N → ℂ) (a : List ℕ) :
    shiftExp ν (expF N a) = natShift ν (expFn N a) := rfl

/-- A polynomial with the exponents of `F.G` and the coefficients `r`. -/
noncomputable def poly (r : List ℕ → ℝ) : MvPolynomial (Fin N) ℝ :=
  (W.F.G.map fun t => MvPolynomial.monomial (expF N t.1) (r t.1)).sum

theorem evLin_poly (f : (Fin N →₀ ℕ) → ℂ) (r : List ℕ → ℝ) :
    evLin f (W.poly r) = (W.F.G.map fun t => (r t.1 : ℂ) * f (expF N t.1)).sum := by
  rw [poly, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ => evLin_monomial f _ _)

theorem mem_support_poly {r : List ℕ → ℝ} {α : Fin N →₀ ℕ} (h : α ∈ (W.poly r).support) :
    ∃ t ∈ W.F.G, α = expF N t.1 := by
  have key : ∀ P : NPoly, α ∈ (P.map fun t =>
      MvPolynomial.monomial (expF N t.1) (r t.1)).sum.support → ∃ t ∈ P, α = expF N t.1 := by
    intro P
    induction P with
    | nil => simp
    | cons t P ih =>
      intro h
      rw [List.map_cons, List.sum_cons] at h
      rcases Finset.mem_union.1 (MvPolynomial.support_add h) with h | h
      · exact ⟨t, List.mem_cons_self,
          Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset h)⟩
      · obtain ⟨s, hs, he⟩ := ih h
        exact ⟨s, List.mem_cons_of_mem _ hs, he⟩
  exact key _ h

theorem eval_poly (x : Fin N → ℝ) : MvPolynomial.eval x (W.poly W.c) = W.g x := by
  rw [poly, map_list_sum, List.map_map, g]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp [mono, expF, expFn, MvPolynomial.eval_monomial, Finsupp.prod_fintype]

theorem X_mul_pderiv_poly (b : Fin N) (r : List ℕ → ℝ) :
    MvPolynomial.X b * MvPolynomial.pderiv b (W.poly r) =
      W.poly fun a => (a.getD b 0 : ℕ) * r a := by
  rw [poly, poly, map_list_sum, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, MvPolynomial.X_mul_pderiv_monomial]
  simp [expF, expFn, MvPolynomial.smul_monomial, nsmul_eq_mul]

/-- The right side of the facet relation, for a function `J` of the label and the dimension. -/
noncomputable def shiftSum (u : List ℤ) (J : (Fin N → ℂ) → ℂ → ℂ) (ν : Fin N → ℂ) (d : ℂ) : ℂ :=
  (W.F.G.map fun t => (rowNat N u t.1 : ℂ) * W.c t.1 * J (natShift ν (expFn N t.1)) (d + 2)).sum

/-- **The facet relation with real coefficients**, for any row `u` where the integral
converges. -/
theorem facet_relation (u : List ℤ) (ν : Fin N → ℂ) (d : ℂ) (h0 : LPConvergent W.g ν d) :
    slack u ν d * lpIntegral W.g ν d = d / 2 * W.shiftSum u (lpIntegral W.g) ν d := by
  have hg : (fun x => MvPolynomial.eval x (W.poly W.c)) = W.g := funext W.eval_poly
  have hpos : ∀ x ∈ posOrthant N, 0 < MvPolynomial.eval x (W.poly W.c) := fun x hx => by
    rw [W.eval_poly]; exact W.g_pos hx
  have hconv (r : List ℕ → ℝ) : ∀ α ∈ (W.poly r).support,
      LPConvergent (fun x => MvPolynomial.eval x (W.poly W.c)) (shiftExp ν α) (d + 2) :=
    fun α hα => by
      obtain ⟨t, ht, rfl⟩ := W.mem_support_poly hα
      rw [hg]
      exact W.convergent_shift h0 ht
  let f (α : Fin N →₀ ℕ) : ℂ := lpIntegral W.g (shiftExp ν α) (d + 2)
  have hdim := lpIntegral_dimShift hpos ν d (hconv W.c)
  have hibp (b : Fin N) := lpIntegral_ibp hpos b ν d (by rw [hg]; exact h0)
    (by rw [X_mul_pderiv_poly]; exact hconv _)
  simp only [hg] at hdim
  simp only [X_mul_pderiv_poly, hg] at hibp
  rw [← evLin_apply f, evLin_poly] at hdim
  have hibp' (b : Fin N) : ν b * lpIntegral W.g ν d = d / 2 * (W.F.G.map fun t =>
      (((t.1.getD b 0 : ℕ) * W.c t.1 : ℝ) : ℂ) * f (expF N t.1)).sum := by
    have h := W.evLin_poly f fun a => (a.getD b 0 : ℕ) * W.c a
    rw [evLin_apply] at h
    rw [hibp b, ← h]
  have h1 : ∑ b : Fin N, (u.getD b 0 : ℂ) * (ν b * lpIntegral W.g ν d) =
      d / 2 * (W.F.G.map fun t => (∑ b : Fin N, (u.getD b 0 : ℂ) * (t.1.getD b 0 : ℂ)) *
        (W.c t.1 * f (expF N t.1))).sum := by
    simp only [hibp']
    induction W.F.G with
    | nil => simp
    | cons t P ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
      congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      ring
  have h2 : slack u ν d * lpIntegral W.g ν d =
      ∑ b : Fin N, (u.getD b 0 : ℂ) * (ν b * lpIntegral W.g ν d) +
        (u.getD N 0 : ℂ) * (d / 2) * lpIntegral W.g ν d := by
    rw [slack, add_mul, Finset.sum_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun b _ => by ring)
  rw [h2, h1]
  conv_lhs => rw [hdim]
  rw [mul_comm (u.getD N 0 : ℂ), mul_assoc, ← mul_add, ← List.sum_map_mul_left,
    ← List.sum_map_add, shiftSum]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun t _ => ?_))
  simp only [rowNat, f, shiftExp_expF]
  push_cast
  ring

end WeightFamily

end QED.DimReg.LineCont
