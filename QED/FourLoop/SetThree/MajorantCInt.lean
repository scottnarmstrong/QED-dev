/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.MajorantC
import all QED.ThreeLoopE.SetEF3cDomMaj
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two majorants of f3c with small powers of the photon parameters

`cPh α = cLam α₀ · cLam α₁ · cLam α₂` is the weight of the three photon parameters. The conditions
on the exponent vectors of the majorants of f3c are strict inequalities between multiples of
`1 / 12`; they have room for the powers `1 / 1000` of the weight.

* `cMajS_integrable`: the shifted majorant times `cPh` is integrable.
* `cMajD_integrable`: the direct majorant times `cPh` is integrable. Here the bound
  `R ≤ min (M, T)` for the sum `R` of the pair without shift is used with a slightly smaller power
  of `T / R` than without the weight, so that the integral over this pair converges at zero.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.FourLoop.SetThree

open QED.ThreeLoopE.SetESep QED.ThreeLoopE.SetEOv

/-- The weight of the three photon parameters. -/
@[expose] noncomputable def cPh (α : Fin 8 → ℝ) : ℝ := cLam (α 1) * cLam (α 2) * cLam (α 0)

theorem measurable_cPh : Measurable cPh := by
  have ml := measurable_cLam
  unfold cPh; fun_prop

theorem cPh_pos {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) : 0 < cPh α :=
  mul_pos (mul_pos (cLam_pos (h 1)) (cLam_pos (h 2))) (cLam_pos (h 0))

theorem enorm_cPh_mk {p q r t : ℝ × ℝ} (hp : 0 < p.1) (hr : 0 < r.1) (ht : 0 < t.1) :
    ‖cPh (ovMk (p, q, r, t))‖ₑ =
      ENNReal.ofReal (cLam p.1) * ENNReal.ofReal (cLam r.1) * ENNReal.ofReal (cLam t.1) := by
  have a := cLam_pos hp; have b := cLam_pos hr; have c := cLam_pos ht
  change ‖cLam p.1 * cLam r.1 * cLam t.1‖ₑ = _
  rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]

/-! ### Two general forms -/

section General

variable {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {g h : ℝ × ℝ → ℝ≥0∞} {G : (Fin 8 → ℝ) → ℝ}
  {τ₂ τ₇ : ℝ × ℝ → ℝ × ℝ → ℝ} {τ₀ τ₃ : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ}

/-- A function bounded by a product of block densities at shifted arguments is integrable with the
weight. -/
theorem cPh_integrable_shift (hG : Measurable G) (hF : Measurable F) (hg : Measurable g)
    (hh : Measurable h) {K : ℝ≥0∞} (hK : K ≠ ∞) (rg : CReg K g) (rh : CReg K h)
    (iF : ∫⁻ p, ∫⁻ q, ENNReal.ofReal (cLam p.1) * F (p, q) ∂ovQ ∂ovQ < ∞)
    (ig : ∫⁻ r, ENNReal.ofReal (cLam r.1) * g r ∂ovQ < ∞)
    (ih : ∫⁻ t, ENNReal.ofReal (cLam t.1) * h t ∂ovQ < ∞)
    (b : ∀ p q r t : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → 0 < q.1 ∧ 0 < q.2 → 0 < r.1 ∧ 0 < r.2 →
      0 < t.1 ∧ 0 < t.2 → ‖G (ovMk (p, q, r, t))‖ₑ ≤
        F (p, q) * g (r.1 + max (τ₂ p q) 0, r.2 + max (τ₇ p q) 0) *
          h (t.1 + max (τ₀ p q r) 0, t.2 + max (τ₃ p q r) 0)) :
    IntegrableOn (fun α => cPh α * G α) ovOrth := by
  have ml := measurable_cLam
  have hm : Measurable fun α => cPh α * G α := measurable_cPh.mul hG
  refine ov_integrableOn hm ?_
  rw [ov_lintegral_eight hm.enorm]
  have hK' : 2 + 2 * K < ∞ :=
    ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top (by simp) hK.lt_top⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top iF (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK' ig)
    (ENNReal.mul_lt_top hK' ih)))
  refine le_trans ?_ (cLam_shifted (F := fun x => ENNReal.ofReal (cLam x.1.1) * F x) (by fun_prop)
    hg hh hK rg rh (fun p q => le_max_right (τ₂ p q) 0)
    (fun p q => le_max_right (τ₇ p q) 0) (fun p q r => le_max_right (τ₀ p q r) 0)
    fun p q r => le_max_right (τ₃ p q r) 0)
  refine lintegral_mono_ae (ovQ_ae.mono fun p hp => lintegral_mono_ae (ovQ_ae.mono fun q hq =>
    lintegral_mono_ae (ovQ_ae.mono fun r hr => lintegral_mono_ae (ovQ_ae.mono fun t ht => ?_))))
  rw [enorm_mul, enorm_cPh_mk hp.1 hr.1 ht.1]
  refine (mul_le_mul_right (b p q r t hp hq hr ht) _).trans (le_of_eq ?_)
  ring

/-- The same for the core-dominated form. -/
theorem cPh_integrable_direct (hG : Measurable G) (hF : Measurable F) (hh : Measurable h)
    {M : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hM : Measurable M)
    (M0 : ∀ p q : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → 0 < q.1 ∧ 0 < q.2 → 0 < M (p, q)) {κ : ℝ}
    (h₀ : 0 ≤ κ) (h₁ : κ < 3 - 1 / 1000) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (rh : CReg K fun t => h t * ENNReal.ofReal ((t.1 + t.2) ^ κ))
    (iF : ∫⁻ p, ∫⁻ q, ENNReal.ofReal (cLam p.1) * F (p, q) * ENNReal.ofReal
      (M (p, q) ^ (3 - κ + 1 / 1000) + M (p, q) ^ (3 - κ + -(1 / 1000))) ∂ovQ ∂ovQ < ∞)
    (ih : ∫⁻ t, ENNReal.ofReal (cLam t.1) * (h t * ENNReal.ofReal ((t.1 + t.2) ^ κ)) ∂ovQ < ∞)
    (b : ∀ p q r t : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → 0 < q.1 ∧ 0 < q.2 → 0 < r.1 ∧ 0 < r.2 →
      0 < t.1 ∧ 0 < t.2 → G (ovMk (p, q, r, t)) ≠ 0 →
        (r.1 + r.2 ≤ M (p, q) ∧ r.1 + r.2 ≤ t.1 + max (τ₀ p q r) 0 + (t.2 + max (τ₃ p q r) 0)) ∧
          ‖G (ovMk (p, q, r, t))‖ₑ ≤
          F (p, q) * (ENNReal.ofReal r.2 *
            h (t.1 + max (τ₀ p q r) 0, t.2 + max (τ₃ p q r) 0))) :
    IntegrableOn (fun α => cPh α * G α) ovOrth := by
  have ml := measurable_cLam
  have hm : Measurable fun α => cPh α * G α := measurable_cPh.mul hG
  refine ov_integrableOn hm ?_
  rw [ov_lintegral_eight hm.enorm]
  obtain ⟨C, hC, bd⟩ := cLam_direct (F := fun x => ENNReal.ofReal (cLam x.1.1) * F x)
    (by fun_prop) hh hM M0 (fun p q r => le_max_right (τ₀ p q r) 0)
    (fun p q r => le_max_right (τ₃ p q r) 0) h₀ h₁ hK rh
  refine lt_of_le_of_lt (le_trans ?_ bd) (ENNReal.mul_lt_top hC (ENNReal.mul_lt_top iF ih))
  refine lintegral_mono_ae (ovQ_ae.mono fun p hp => lintegral_mono_ae (ovQ_ae.mono fun q hq =>
    lintegral_mono_ae (ovQ_ae.mono fun r hr => lintegral_mono_ae (ovQ_ae.mono fun t ht => ?_))))
  by_cases h0 : G (ovMk (p, q, r, t)) = 0
  · simp [h0]
  obtain ⟨b1, b3⟩ := b p q r t hp hq hr ht h0
  rw [indicator_of_mem (by exact b1), enorm_mul, enorm_cPh_mk hp.1 hr.1 ht.1]
  refine (mul_le_mul_right b3 _).trans (le_of_eq ?_)
  ring

end General

/-! ### The block densities -/

/-- A block density changes by a bounded factor with the photon parameter. -/
theorem sepBlock_reg (p q r : ℝ) : CReg (ENNReal.ofReal ((4 : ℝ) ^ |p| * 4 ^ |q| * 4 ^ |r|))
    fun x => ENNReal.ofReal (sepBlock p q r x.1 x.2) := by
  intro x y b hx hxy hy hb
  have hy0 : 0 < y := hx.trans_le hxy
  have hu := add_pos hx hb; have hv := add_pos hy0 hb
  have xu := div_pos hx hu; have yv := div_pos hy0 hv
  have bu := div_pos hb hu; have bv := div_pos hb hv
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 := rpow_le_four hu hv (by linarith) (by linarith) p
  have e2 := rpow_le_four bu bv
    (by rw [← mul_div_assoc, div_le_div_iff₀ hu hv]; nlinarith)
    (by rw [← mul_div_assoc, div_le_div_iff₀ hv hu]; nlinarith) q
  have e3 := rpow_le_four xu yv
    (by rw [← mul_div_assoc, div_le_div_iff₀ hu hv]; nlinarith [mul_pos hx hy0, mul_pos hx hb])
    (by rw [← mul_div_assoc, div_le_div_iff₀ hv hu]; nlinarith [mul_pos hx hy0, mul_pos hx hb]) r
  have e4 : Real.exp (-((x + b) * (b / (x + b)) ^ 2)) ≤
      Real.exp (-((y + b) * (b / (y + b)) ^ 2)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have a1 : (y + b) * (b / (y + b)) ^ 2 = b ^ 2 / (y + b) := by field_simp
    have a2 : (x + b) * (b / (x + b)) ^ 2 = b ^ 2 / (x + b) := by field_simp
    rw [a1, a2]
    exact div_le_div_of_nonneg_left (by positivity) hu (by linarith)
  have p1 := Real.rpow_nonneg hu.le p; have p2 := Real.rpow_nonneg bu.le q
  have p3 := Real.rpow_nonneg xu.le r
  have p1' := Real.rpow_nonneg hv.le p; have p2' := Real.rpow_nonneg bv.le q
  have p3' := Real.rpow_nonneg yv.le r
  simp only [sepBlock]
  calc _ ≤ (4 : ℝ) ^ |p| * (y + b) ^ p * (4 ^ |q| * (b / (y + b)) ^ q) *
        (4 ^ |r| * (y / (y + b)) ^ r) * Real.exp (-((y + b) * (b / (y + b)) ^ 2)) := by gcongr
    _ = _ := by ring

theorem CReg.mono {K K' : ℝ≥0∞} {g : ℝ × ℝ → ℝ≥0∞} (h : CReg K g) (hK : K ≤ K') : CReg K' g :=
  fun x y b h0 h1 h2 hb => (h x y b h0 h1 h2 hb).trans (mul_le_mul_left hK _)

/-- The small powers of the photon parameter change the exponents of a block. -/
theorem cLam_mul_sepBlock (p q r : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cLam a * sepBlock p q r a b = sepBlock (p + 1 / 1000) q (r + 1 / 1000) a b +
      sepBlock (p + -(1 / 1000)) q (r + -(1 / 1000)) a b := by
  have hV := add_pos ha hb
  have hx := div_pos ha hV
  have e (s : ℝ) : a ^ s = (a + b) ^ s * (a / (a + b)) ^ s := by
    rw [← Real.mul_rpow hV.le hx.le, mul_div_cancel₀ _ hV.ne']
  simp only [sepBlock, Real.rpow_add hV, Real.rpow_add hx]
  rw [cLam, e (1 / 1000), e (-(1 / 1000))]
  ring

theorem cLam_sepBlock_lt_top {p q r : ℝ} (hp : -2 + 1 / 1000 < p) (hr : -1 + 1 / 1000 < r)
    (hq : 2 * p + 3 + 1 / 500 < q) :
    ∫⁻ x, ENNReal.ofReal (cLam x.1) * ENNReal.ofReal (sepBlock p q r x.1 x.2) ∂ovQ < ∞ := by
  have i1 := sepBlock_lintegral_lt_top (p := p + 1 / 1000) (q := q) (r := r + 1 / 1000)
    (by linarith) (by linarith) (by linarith)
  have i2 := sepBlock_lintegral_lt_top (p := p + -(1 / 1000)) (q := q) (r := r + -(1 / 1000))
    (by linarith) (by linarith) (by linarith)
  have m (p q r : ℝ) : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (sepBlock p q r x.1 x.2) :=
    (measurable_sepBlock p q r).ennreal_ofReal
  refine lt_of_le_of_lt (ovQ_mono (g := fun x =>
    ENNReal.ofReal (sepBlock (p + 1 / 1000) q (r + 1 / 1000) x.1 x.2) +
      ENNReal.ofReal (sepBlock (p + -(1 / 1000)) q (r + -(1 / 1000)) x.1 x.2))
    fun a b ha hb => ?_) ?_
  · simp only
    rw [← ENNReal.ofReal_mul (cLam_pos ha).le, cLam_mul_sepBlock p q r ha hb,
      ENNReal.ofReal_add (sepBlock_nonneg _ _ _ ha hb) (sepBlock_nonneg _ _ _ ha hb)]
  · rw [lintegral_add_left (m _ _ _), ovQ_lintegral (m _ _ _), ovQ_lintegral (m _ _ _)]
    exact ENNReal.add_lt_top.2 ⟨i1, i2⟩

theorem cLam_sepE_finite {e : List ℤ} {i : ℕ} (h : ovOkSep e i = true) {s : ℝ}
    (hs : |s| ≤ 1 / 32) :
    ∫⁻ r, ENNReal.ofReal (cLam r.1) * ENNReal.ofReal (ovSepE e i s r) ∂ovQ < ∞ := by
  simp only [ovOkSep, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := cast_lt' h1; have h2 := cast_lt' h2; have h3 := cast_lt' h3
  push_cast at h1 h2 h3
  have := abs_le.1 hs
  exact cLam_sepBlock_lt_top (by linarith) (by linarith) (by linarith)

/-! ### The core density -/

theorem cLam_core_lt_top {P Q e₁ e₄ e₅ e₆ : ℝ} (h₁ : -1 + 1 / 1000 < e₁) (h₄ : -1 < e₄)
    (h₅ : -1 < e₅) (h₆ : -1 < e₆) (hV : 1 / 1000 < P + Q + e₁ + e₄ + e₅ + e₆ + 4)
    (hX : 1 / 500 < -(2 * P + Q + 2 * e₁ + e₄ + e₅ + e₆ + 5)) :
    ∫⁻ p, ∫⁻ q, ENNReal.ofReal (cLam p.1) * ENNReal.ofReal (ovCore P Q e₁ e₄ e₅ e₆ p q)
      ∂ovQ ∂ovQ < ∞ := by
  have i1 := ovCore_lintegral_lt_top (P := P) (Q := Q) (e₁ := e₁ + 1 / 1000) (by linarith) h₄ h₅ h₆
    (by linarith) (by linarith)
  have i2 := ovCore_lintegral_lt_top (P := P) (Q := Q) (e₁ := e₁ + -(1 / 1000)) (by linarith)
    h₄ h₅ h₆ (by linarith) (by linarith)
  let f (e : ℝ) (p q : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (ovCore P Q e e₄ e₅ e₆ p q)
  have m (e : ℝ) : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => f e x.1 x.2 :=
    (measurable_ovCore P Q e e₄ e₅ e₆).ennreal_ofReal
  calc _ ≤ ∫⁻ p, ∫⁻ q, (f (e₁ + 1 / 1000) p q + f (e₁ + -(1 / 1000)) p q) ∂ovQ ∂ovQ := by
        refine lintegral_mono_ae (ovQ_ae.mono fun p hp => lintegral_mono_ae
          (ovQ_ae.mono fun q hq => le_of_eq ?_))
        obtain ⟨a1, a4⟩ := hp; obtain ⟨a5, a6⟩ := hq
        have n (e : ℝ) : 0 ≤ ovCore P Q e e₄ e₅ e₆ p q := by unfold ovCore; positivity
        simp only [f]
        rw [← ENNReal.ofReal_mul (cLam_pos a1).le, ← ENNReal.ofReal_add (n _) (n _)]
        congr 1
        simp only [ovCore, cLam, Real.rpow_add a1]; ring
    _ = (∫⁻ p, ∫⁻ q, f (e₁ + 1 / 1000) p q ∂ovQ ∂ovQ) +
          ∫⁻ p, ∫⁻ q, f (e₁ + -(1 / 1000)) p q ∂ovQ ∂ovQ := by
        have m1 : Measurable fun p => ∫⁻ q, f (e₁ + 1 / 1000) p q ∂ovQ :=
          (m _).lintegral_prod_right'
        rw [← lintegral_add_left m1]
        exact lintegral_congr fun p =>
          lintegral_add_left ((m (e₁ + 1 / 1000)).comp (measurable_const.prodMk measurable_id)) _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨i1, i2⟩

theorem cLam_coreE_finite {e : List ℤ} (h : ovOkCore e = true) {s : ℝ} (hs : |s| ≤ 1 / 32) :
    ∫⁻ p, ∫⁻ q, ENNReal.ofReal (cLam p.1) * ENNReal.ofReal (ovCoreE e s (p, q)) ∂ovQ ∂ovQ < ∞ := by
  simp only [ovOkCore, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h1 := cast_lt' h1; have h2 := cast_lt' h2; have h3 := cast_lt' h3
  have h4 := cast_lt' h4; have h5 := cast_lt' h5; have h6 := cast_lt' h6
  push_cast at h1 h2 h3 h4 h5 h6
  have := abs_le.1 hs
  exact cLam_core_lt_top (by linarith) (by linarith) (by linarith) (by linarith)
    (by push_cast; linarith) (by push_cast; linarith)

/-- The core integral of the direct form. -/
theorem cLam_coreE_pair_finite {e : List ℤ} (he : e.length = 12) {k : ℕ} {n : ℤ}
    (h : ovOkCore (ovAdd e (ovSmul n (ovPairV k))) = true) {s s' : ℝ} (hs : |s| ≤ 1 / 96)
    (hs' : |s'| ≤ 1 / 50) : ∫⁻ p, ∫⁻ q, ENNReal.ofReal (cLam p.1) *
      ENNReal.ofReal (ovCoreE e s (p, q) * ovMass k (p, q) ^ ((n : ℝ) / 12 + s'))
        ∂ovQ ∂ovQ < ∞ := by
  match e, he with
  | [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11], _ =>
  have a := abs_le.1 hs; have b := abs_le.1 hs'
  have key : ∃ P Q f₁ f₄ f₅ f₆ : ℝ, (-1 + 1 / 1000 < f₁ ∧ -1 < f₄ ∧ -1 < f₅ ∧ -1 < f₆ ∧
      1 / 1000 < P + Q + f₁ + f₄ + f₅ + f₆ + 4 ∧
      1 / 500 < -(2 * P + Q + 2 * f₁ + f₄ + f₅ + f₆ + 5)) ∧
      ∀ p q : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → 0 < q.1 ∧ 0 < q.2 →
        ovCoreE [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] s (p, q) *
          ovMass k (p, q) ^ ((n : ℝ) / 12 + s') = ovCore P Q f₁ f₄ f₅ f₆ p q := by
    have ei : ∀ i : ℤ, Int.mul n i = n * i := fun i => rfl
    have ea : ∀ i j : ℤ, Int.add i j = i + j := fun i j => rfl
    rcases k with _ | _ | _ | k <;>
      simp only [ovPairV, ovSmul, List.map_cons, List.map_nil, ovAdd, ovOkCore, ei, ea,
        List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true, decide_eq_true_eq, mul_one,
        mul_zero, add_zero] at h <;>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h <;>
      have h1 := cast_lt' h1 <;> have h2 := cast_lt' h2 <;> have h3 := cast_lt' h3 <;>
      have h4 := cast_lt' h4 <;> have h5 := cast_lt' h5 <;> have h6 := cast_lt' h6 <;>
      push_cast at h1 h2 h3 h4 h5 h6
    · refine ⟨_, _, _, _, _, _, ?_, fun p q hp hq => (core_mul hp hq).1⟩
      push_cast [List.getD_cons_zero, List.getD_cons_succ]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨_, _, _, _, _, _, ?_, fun p q hp hq => (core_mul hp hq).2.1⟩
      push_cast [List.getD_cons_zero, List.getD_cons_succ]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨_, _, _, _, _, _, ?_, fun p q hp hq => (core_mul hp hq).2.2.1⟩
      push_cast [List.getD_cons_zero, List.getD_cons_succ]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨_, _, _, _, _, _, ?_, fun p q hp hq => (core_mul hp hq).2.2.2⟩
      push_cast [List.getD_cons_zero, List.getD_cons_succ]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨P, Q, f₁, f₄, f₅, f₆, ⟨c1, c2, c3, c4, c5, c6⟩, hk⟩ := key
  refine lt_of_le_of_lt ?_ (cLam_core_lt_top c1 c2 c3 c4 c5 c6)
  exact lintegral_mono_ae (ovQ_ae.mono fun p hp => lintegral_mono_ae (ovQ_ae.mono fun q hq => by
    rw [hk p q hp hq]))

/-! ### The two majorants -/

/-- **The shifted majorant is integrable with the weight of the photon parameters.** -/
theorem cMajS_integrable {pt : (Fin 8 → ℝ) → OvPt} (H : OvShape pt)
    {e : List ℤ} (he : ovOkS e = true)
    {s : ℝ × ℝ × ℝ} (hs : OvSmall s) :
    IntegrableOn (fun α => cPh α * ovMajS pt e s α) ovOrth := by
  simp only [ovOkS, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h3, h4⟩ := he
  have hl : e.length = 12 := Nat.eq_of_beq_eq_true h1
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨τ₂, τ₇, τ₀, τ₃, hτ⟩ := H.shift
  have hm : Measurable (ovMajS pt e s) := by
    have h1 := measurable_ovMon H e; have h2 := measurable_ovExp H
    have h3 := H.V; have h4 := H.W; have h5 := H.T
    unfold ovMajS ovTilt; fun_prop
  refine cPh_integrable_shift (τ₂ := τ₂) (τ₇ := τ₇) (τ₀ := τ₀) (τ₃ := τ₃) hm
    (measurable_ovCoreE e s.1).ennreal_ofReal (measurable_ovSepE e 6 s.2.1).ennreal_ofReal
    (measurable_ovSepE e 9 s.2.2).ennreal_ofReal
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    ((sepBlock_reg _ _ _).mono le_self_add) ((sepBlock_reg _ _ _).mono le_add_self)
    (cLam_coreE_finite h2 (s1.trans (by norm_num))) (cLam_sepE_finite h3 (s2.trans (by norm_num)))
    (cLam_sepE_finite h4 (s3.trans (by norm_num))) fun p q r t hp hq hr ht => ?_
  obtain ⟨⟨t2, t7, t0, t3⟩, e1⟩ := hτ p q r t hp hq hr ht
  rw [max_eq_left t2, max_eq_left t7, max_eq_left t0, max_eq_left t3, ovMajS, e1, ovTilt,
    ovMon_mul_exp hl hp hq ⟨by simp only; linarith [hr.1], by simp only; linarith [hr.2]⟩
      ⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩, enorm_mul, enorm_mul]
  have n1 : 0 ≤ ovCoreE e s.1 (p, q) := by
    obtain ⟨a1, a4⟩ := hp; obtain ⟨a5, a6⟩ := hq
    unfold ovCoreE ovCore; positivity
  have n2 : 0 ≤ ovSepE e 6 s.2.1 (r.1 + τ₂ p q, r.2 + τ₇ p q) :=
    sepBlock_nonneg _ _ _ (by simp only; linarith [hr.1]) (by simp only; linarith [hr.2])
  have n3 : 0 ≤ ovSepE e 9 s.2.2 (t.1 + τ₀ p q r, t.2 + τ₃ p q r) :=
    sepBlock_nonneg _ _ _ (by simp only; linarith [ht.1]) (by simp only; linarith [ht.2])
  rw [Real.enorm_of_nonneg n1, Real.enorm_of_nonneg n2, Real.enorm_of_nonneg n3]

/-- **The direct majorant is integrable with the weight of the photon parameters.** -/
theorem cMajD_integrable {pt : (Fin 8 → ℝ) → OvPt} (H : OvShape pt)
    {k κ : ℕ} {e : List ℤ} (he : ovOkD k κ e = true)
    {s : ℝ × ℝ × ℝ} (hs : OvSmall s) :
    IntegrableOn (fun α => cPh α * ovMajD pt k e s α) ovOrth := by
  classical
  simp only [ovOkD, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨h1, hκ, h2, h3, h4, h5, h6⟩ := he
  have hl : e.length = 12 := Nat.eq_of_beq_eq_true h1
  have hκ : κ ≤ 36 := Nat.le_of_ble_eq_true hκ
  have hκ' : (κ : ℝ) ≤ 36 := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ κ := κ.cast_nonneg
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨τ₂, τ₇, τ₀, τ₃, hτ⟩ := H.shift
  have hm : Measurable (ovMajD pt k e s) := by
    have h1 := measurable_ovMon H e; have h2 := measurable_ovExp₂ H
    have h3 := H.V; have h4 := measurable_ovPair H k; have h5 := H.T
    unfold ovMajD ovTilt
    have m1 : Measurable fun α : Fin 8 → ℝ => α 2 + α 7 := by fun_prop
    exact Measurable.ite ((measurableSet_le m1 (h4.const_mul 8)).inter (measurableSet_le m1 h5))
      (by fun_prop) measurable_const
  have mM := measurable_ovMass k
  have mC := measurable_ovCoreE e s.1
  have mS := measurable_ovSepE e 9 s.2.2
  -- the power of the last block is slightly smaller than without the weight
  set κ' : ℝ := κ / 12 * (1 - 1 / 500) with hκ'
  have k0 : 0 ≤ κ' := by positivity
  have k1 : κ' ≤ 3 * (1 - 1 / 500) := by rw [hκ']; nlinarith
  have k2 : κ' ≤ (κ : ℝ) / 12 := by rw [hκ']; nlinarith
  have k3 : (κ : ℝ) / 12 - 3 / 500 ≤ κ' := by rw [hκ']; nlinarith
  have a2 := abs_le.1 s2; have a3 := abs_le.1 s3
  have fin1 (u : ℝ) (hu : |u| ≤ 1 / 1000) := cLam_coreE_pair_finite hl h2 s1
    (s' := s.2.1 + ((κ : ℝ) / 12 - κ' + u)) (by
      have := abs_le.1 hu; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have eh' (x b : ℝ) (hx : 0 < x) (hb : 0 < b) : ENNReal.ofReal (ovSepE e 9 s.2.2 (x, b)) *
      ENNReal.ofReal ((x + b) ^ κ') = ENNReal.ofReal (sepBlock ((e.getD 9 0 : ℤ) / 12 + s.2.2 + κ')
        ((e.getD 10 0 : ℤ) / 12) ((e.getD 11 0 : ℤ) / 12) x b) := by
    have hT : 0 < x + b := add_pos hx hb
    have n0 : 0 ≤ ovSepE e 9 s.2.2 (x, b) := sepBlock_nonneg _ _ _ hx hb
    rw [← ENNReal.ofReal_mul n0]
    congr 1
    simp only [ovSepE, sepBlock]
    rw [Real.rpow_add hT _ κ']; ring
  obtain ⟨K, hK, reg⟩ : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ CReg K fun x => ENNReal.ofReal (sepBlock
      ((e.getD 9 0 : ℤ) / 12 + s.2.2 + κ') ((e.getD 10 0 : ℤ) / 12) ((e.getD 11 0 : ℤ) / 12)
        x.1 x.2) := ⟨_, ENNReal.ofReal_ne_top, sepBlock_reg _ _ _⟩
  refine cPh_integrable_direct (K := K) (τ₀ := τ₀) (τ₃ := τ₃) hm
    (F := fun x => ENNReal.ofReal (ovCoreE e s.1 x * ovMass k x ^ s.2.1))
    (h := fun x => ENNReal.ofReal (ovSepE e 9 s.2.2 x)) (by fun_prop) (by fun_prop)
    (M := fun x => 8 * ovMass k x) (by fun_prop)
    (fun p q hp hq => mul_pos (by norm_num) (ovMass_pos k hp hq)) (κ := κ') k0 (by linarith)
    hK (fun x y b hx hxy hy hb => ?_) ?_ ?_ fun p q r t hp hq hr ht hG => ?_
  · simp only
    rw [eh' x b hx hb, eh' y b (hx.trans_le hxy) hb]
    exact reg x y b hx hxy hy hb
  · let G (u : ℝ) (p q : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal ((8 : ℝ) ^ (3 - κ' + u)) *
      (ENNReal.ofReal (cLam p.1) * ENNReal.ofReal (ovCoreE e s.1 (p, q) *
        ovMass k (p, q) ^ (((36 - (κ : ℤ) : ℤ) : ℝ) / 12 + (s.2.1 + ((κ : ℝ) / 12 - κ' + u)))))
    have ml := measurable_cLam
    have mG (u : ℝ) : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => G u x.1 x.2 := by
      simp only [G]; fun_prop
    have iG (u : ℝ) (hu : |u| ≤ 1 / 1000) : ∫⁻ p, ∫⁻ q, G u p q ∂ovQ ∂ovQ < ∞ := by
      simp only [G, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (le_of_eq ?_) (fin1 u hu))
      simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ∫⁻ p, ∫⁻ q, (G (1 / 1000) p q + G (-(1 / 1000)) p q) ∂ovQ ∂ovQ := by
          refine lintegral_mono_ae (ovQ_ae.mono fun p hp => lintegral_mono_ae
            (ovQ_ae.mono fun q hq => le_of_eq ?_))
          have hM := ovMass_pos k hp hq
          have n1 : 0 ≤ ovCoreE e s.1 (p, q) := by
            obtain ⟨a1, a4⟩ := hp; obtain ⟨a5, a6⟩ := hq
            unfold ovCoreE ovCore; positivity
          have hc := (cLam_pos hp.1).le
          have ex (u : ℝ) : ((36 - (κ : ℤ) : ℤ) : ℝ) / 12 + (s.2.1 + ((κ : ℝ) / 12 - κ' + u)) =
              s.2.1 + (3 - κ' + u) := by push_cast; ring
          simp only [G, ex]
          rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity), Real.mul_rpow (by norm_num) hM.le,
            Real.mul_rpow (by norm_num) hM.le, Real.rpow_add hM s.2.1 (3 - κ' + 1 / 1000),
            Real.rpow_add hM s.2.1 (3 - κ' + -(1 / 1000))]
          congr 1; ring
      _ = (∫⁻ p, ∫⁻ q, G (1 / 1000) p q ∂ovQ ∂ovQ) +
            ∫⁻ p, ∫⁻ q, G (-(1 / 1000)) p q ∂ovQ ∂ovQ := by
          have m1 : Measurable fun p => ∫⁻ q, G (1 / 1000) p q ∂ovQ :=
            (mG _).lintegral_prod_right'
          rw [← lintegral_add_left m1]
          exact lintegral_congr fun p =>
            lintegral_add_left ((mG (1 / 1000)).comp (measurable_const.prodMk measurable_id)) _
      _ < ∞ := ENNReal.add_lt_top.2 ⟨iG _ (by rw [abs_of_pos (by norm_num)]),
          iG _ (by rw [abs_neg, abs_of_pos (by norm_num)])⟩
  · have h3' := h3
    match e, hl with
    | [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11], _ =>
    have ea : ∀ i j : ℤ, Int.add i j = i + j := fun i j => rfl
    simp only [ovAdd, ovOkSep, ea, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
      decide_eq_true_eq] at h3'
    obtain ⟨c1, c2, c3⟩ := h3'
    have c1 := cast_lt' c1; have c2 := cast_lt' c2; have c3 := cast_lt' c3
    push_cast at c1 c2 c3
    refine lt_of_le_of_lt (ovQ_mono fun a b ha hb => mul_le_mul_right (eh' a b ha hb).le _)
      (cLam_sepBlock_lt_top ?_ ?_ ?_) <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ] <;> linarith
  · obtain ⟨⟨t2, t7, t0, t3⟩, e1⟩ := hτ p q r t hp hq hr ht
    have hr' : 0 < r.1 + τ₂ p q ∧ 0 < r.2 + τ₇ p q := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have ht' : 0 < t.1 + τ₀ p q r ∧ 0 < t.2 + τ₃ p q r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have eP := ovPt_pair k (r.1 + τ₂ p q, r.2 + τ₇ p q) (t.1 + τ₀ p q r, t.2 + τ₃ p q r) hp hq
    have hc : (r.1 + r.2 ≤ 8 * ovMass k (p, q) ∧
        r.1 + r.2 ≤ t.1 + τ₀ p q r + (t.2 + τ₃ p q r)) := by
      by_contra hc
      refine hG ?_
      rw [ovMajD, e1, eP]
      exact ite_eq_right hc
    have hM := ovMass_pos k hp hq
    have eG : ovMajD pt k e s (ovMk (p, q, r, t)) = r.2 * (ovMon e (ovPtMk p q
        (r.1 + τ₂ p q, r.2 + τ₇ p q) (t.1 + τ₀ p q r, t.2 + τ₃ p q r)).log * (ovPtMk p q
        (r.1 + τ₂ p q, r.2 + τ₇ p q) (t.1 + τ₀ p q r, t.2 + τ₃ p q r)).exp₂ *
        ovTilt s (ovPtMk p q (r.1 + τ₂ p q, r.2 + τ₇ p q) (t.1 + τ₀ p q r, t.2 + τ₃ p q r)).V
          (ovMass k (p, q))
          (ovPtMk p q (r.1 + τ₂ p q, r.2 + τ₇ p q) (t.1 + τ₀ p q r, t.2 + τ₃ p q r)).T) := by
      rw [ovMajD, e1, eP]
      exact ite_eq_left hc
    have key := ovMon_mul_exp (r := (r.1 + τ₂ p q, r.2 + τ₇ p q))
      (t := (t.1 + τ₀ p q r, t.2 + τ₃ p q r)) hl hp hq hr' ht' s.1 0 s.2.2
    have n1 : 0 ≤ ovCoreE e s.1 (p, q) := by
      obtain ⟨a1, a4⟩ := hp; obtain ⟨a5, a6⟩ := hq
      unfold ovCoreE ovCore; positivity
    have n3 : 0 ≤ ovSepE e 9 s.2.2 (t.1 + τ₀ p q r, t.2 + τ₃ p q r) :=
      sepBlock_nonneg _ _ _ ht'.1 ht'.2
    set w : ℝ := Real.exp (-((r.1 + τ₂ p q + (r.2 + τ₇ p q)) *
      ((r.2 + τ₇ p q) / (r.1 + τ₂ p q + (r.2 + τ₇ p q))) ^ 2)) with hw
    have w0 : 0 < w := Real.exp_pos _
    have b6 : ovSepE e 6 0 (r.1 + τ₂ p q, r.2 + τ₇ p q) / w ≤ 1 := by
      have h5' : (0 : ℝ) ≤ (e.getD 7 0 : ℤ) := by exact_mod_cast h5
      have h6' : (0 : ℝ) ≤ (e.getD 8 0 : ℤ) := by exact_mod_cast h6
      have hs : 0 < r.1 + τ₂ p q + (r.2 + τ₇ p q) := add_pos hr'.1 hr'.2
      have a := Real.rpow_le_one (div_pos hr'.2 hs).le
        ((div_le_one hs).2 (by linarith [hr'.1])) (div_nonneg h5' (by norm_num : (0 : ℝ) ≤ 12))
      have b := Real.rpow_le_one (div_pos hr'.1 hs).le
        ((div_le_one hs).2 (by linarith [hr'.2])) (div_nonneg h6' (by norm_num : (0 : ℝ) ≤ 12))
      simp only [ovSepE, sepBlock, h4, Int.cast_zero, zero_div, add_zero, Real.rpow_zero, one_mul]
      rw [← hw, mul_div_cancel_right₀ _ w0.ne']
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (div_pos hr'.1 hs).le _) a).trans b
    rw [max_eq_left t0, max_eq_left t3]
    refine ⟨hc, ?_⟩
    have eX : ovMajD pt k e s (ovMk (p, q, r, t)) = ovCoreE e s.1 (p, q) *
        ovMass k (p, q) ^ s.2.1 * (r.2 * ovSepE e 9 s.2.2 (t.1 + τ₀ p q r, t.2 + τ₃ p q r)) *
          (ovSepE e 6 0 (r.1 + τ₂ p q, r.2 + τ₇ p q) / w) := by
      have k2 : (ovPtMk p q (r.1 + τ₂ p q, r.2 + τ₇ p q)
          (t.1 + τ₀ p q r, t.2 + τ₃ p q r)).W ^ (0 : ℝ) = 1 := Real.rpow_zero _
      rw [k2, mul_one, OvPt.exp_eq, show Real.exp (-((ovPtMk p q (r.1 + τ₂ p q, r.2 + τ₇ p q)
        (t.1 + τ₀ p q r, t.2 + τ₃ p q r)).W * (ovPtMk p q (r.1 + τ₂ p q, r.2 + τ₇ p q)
        (t.1 + τ₀ p q r, t.2 + τ₃ p q r)).y ^ 2)) = w from rfl] at key
      have hu : ovSepE e 6 0 (r.1 + τ₂ p q, r.2 + τ₇ p q) =
          ovSepE e 6 0 (r.1 + τ₂ p q, r.2 + τ₇ p q) / w * w := (div_mul_cancel₀ _ w0.ne').symm
      rw [hu] at key
      rw [eG, ovTilt]
      refine mul_right_cancel₀ w0.ne' ?_
      linear_combination r.2 * ovMass k (p, q) ^ s.2.1 * key
    have r0 := hr.2.le
    have n6 : 0 ≤ ovSepE e 6 0 (r.1 + τ₂ p q, r.2 + τ₇ p q) := sepBlock_nonneg _ _ _ hr'.1 hr'.2
    rw [eX, Real.enorm_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul hr.2.le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) b6)

end QED.FourLoop.SetThree
