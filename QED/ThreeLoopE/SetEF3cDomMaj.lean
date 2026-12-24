/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomInt
public import QED.ThreeLoopE.SetEF3cDomGate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrable majorants with integer exponent vectors

A majorant is a monomial in the block coordinates times the exponential. In the shifted form the
two outer pairs of parameters are shifted, and the integral factors into the core integral and two
block integrals. In the direct form the pair `(α₂, α₇)` is not shifted: its sum is at most the sum
of the last block and at most a multiple of the core mass of the sector.

`ovOkS` and `ovOkD` are the linear conditions on an exponent vector, checked by evaluation. They
have room for a small change of the exponents of `V`, `W`, `T`, which is used for the dependence
on the dimension.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.ThreeLoopE.SetEOv

open SetESep

/-! ### Two general forms -/

section General

variable {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {g h : ℝ × ℝ → ℝ≥0∞} {G : (Fin 8 → ℝ) → ℝ}
  {τ₂ τ₇ : ℝ × ℝ → ℝ × ℝ → ℝ} {τ₀ τ₃ : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ}

theorem ov_integrableOn (hG : Measurable G) (hf : ∫⁻ α in ovOrth, ‖G α‖ₑ < ∞) :
    IntegrableOn G ovOrth := ⟨hG.aestronglyMeasurable, hf⟩

/-- A function bounded by a product of block densities at shifted arguments is integrable. -/
theorem ov_integrable_shift (hG : Measurable G) (hF : Measurable F) (hg : Measurable g)
    (hh : Measurable h) (iF : ∫⁻ p, ∫⁻ q, F (p, q) ∂ovQ ∂ovQ < ∞) (ig : ∫⁻ r, g r ∂ovQ < ∞)
    (ih : ∫⁻ t, h t ∂ovQ < ∞)
    (b : ∀ p q r t : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → 0 < q.1 ∧ 0 < q.2 → 0 < r.1 ∧ 0 < r.2 →
      0 < t.1 ∧ 0 < t.2 → ‖G (ovMk (p, q, r, t))‖ₑ ≤
        F (p, q) * g (r.1 + max (τ₂ p q) 0, r.2 + max (τ₇ p q) 0) *
          h (t.1 + max (τ₀ p q r) 0, t.2 + max (τ₃ p q r) 0)) :
    IntegrableOn G ovOrth := by
  refine ov_integrableOn hG ?_
  rw [ov_lintegral_eight hG.enorm]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top iF (ENNReal.mul_lt_top ig ih))
  refine le_trans ?_ (ov_shifted hF hg hh (fun p q => le_max_right (τ₂ p q) 0)
    (fun p q => le_max_right (τ₇ p q) 0) (fun p q r => le_max_right (τ₀ p q r) 0)
    fun p q r => le_max_right (τ₃ p q r) 0)
  exact lintegral_mono_ae (ovQ_ae.mono fun p hp => lintegral_mono_ae (ovQ_ae.mono fun q hq =>
    lintegral_mono_ae (ovQ_ae.mono fun r hr => lintegral_mono_ae (ovQ_ae.mono fun t ht =>
      b p q r t hp hq hr ht))))

/-- The same for the core-dominated form. -/
theorem ov_integrable_direct (hG : Measurable G) (hF : Measurable F) (hh : Measurable h)
    {M : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hM : Measurable M) {κ : ℝ} (h₀ : 0 ≤ κ) (h₁ : κ ≤ 3)
    (iF : ∫⁻ p, ∫⁻ q, F (p, q) * ENNReal.ofReal (max (M (p, q)) 0 ^ (3 - κ)) ∂ovQ ∂ovQ < ∞)
    (ih : ∫⁻ t, h t * ENNReal.ofReal ((t.1 + t.2) ^ κ) ∂ovQ < ∞)
    (b : ∀ p q r t : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → 0 < q.1 ∧ 0 < q.2 → 0 < r.1 ∧ 0 < r.2 →
      0 < t.1 ∧ 0 < t.2 → G (ovMk (p, q, r, t)) ≠ 0 →
        (r.1 + r.2 ≤ M (p, q) ∧ r.1 + r.2 ≤ t.1 + max (τ₀ p q r) 0 + (t.2 + max (τ₃ p q r) 0)) ∧
          ‖G (ovMk (p, q, r, t))‖ₑ ≤
          F (p, q) * (ENNReal.ofReal r.2 *
            h (t.1 + max (τ₀ p q r) 0, t.2 + max (τ₃ p q r) 0))) :
    IntegrableOn G ovOrth := by
  refine ov_integrableOn hG ?_
  rw [ov_lintegral_eight hG.enorm]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top iF ih)
  refine le_trans ?_ (ov_direct hF hh hM (fun p q r => le_max_right (τ₀ p q r) 0)
    (fun p q r => le_max_right (τ₃ p q r) 0) h₀ h₁)
  refine lintegral_mono_ae (ovQ_ae.mono fun p hp => lintegral_mono_ae (ovQ_ae.mono fun q hq =>
    lintegral_mono_ae (ovQ_ae.mono fun r hr => lintegral_mono_ae (ovQ_ae.mono fun t ht => ?_))))
  by_cases h0 : G (ovMk (p, q, r, t)) = 0
  · simp [h0]
  obtain ⟨⟨b1, b2⟩, b3⟩ := b p q r t hp hq hr ht h0
  have t0 := le_max_right (τ₀ p q r) 0
  have t3 := le_max_right (τ₃ p q r) 0
  rw [indicator_of_mem]
  · exact b3
  · exact ⟨b1.trans (le_max_left _ _), b2, by simp only; linarith [ht.1],
      by simp only; linarith [ht.2]⟩

end General

/-! ### The densities -/

/-- The point with core `(p, q)`, second block `r` and last block `t`. -/
@[expose] noncomputable def ovPtMk (p q r t : ℝ × ℝ) : OvPt where
  V := p.1 + (p.2 + (q.1 + q.2))
  x₁ := p.1 / (p.1 + (p.2 + (q.1 + q.2)))
  x₄ := p.2 / (p.1 + (p.2 + (q.1 + q.2)))
  x₅ := q.1 / (p.1 + (p.2 + (q.1 + q.2)))
  x₆ := q.2 / (p.1 + (p.2 + (q.1 + q.2)))
  W := r.1 + r.2
  y := r.2 / (r.1 + r.2)
  T := t.1 + t.2
  z := t.2 / (t.1 + t.2)

/-- The exponential of a point. -/
@[expose] noncomputable def OvPt.exp (p : OvPt) : ℝ :=
  Real.exp (-(p.V * (p.x₄ + (p.x₅ + p.x₆)) ^ 2)) * Real.exp (-(p.W * p.y ^ 2)) *
    Real.exp (-(p.T * p.z ^ 2))

/-- The exponential without the factor of the second block. -/
@[expose] noncomputable def OvPt.exp₂ (p : OvPt) : ℝ :=
  Real.exp (-(p.V * (p.x₄ + (p.x₅ + p.x₆)) ^ 2)) * Real.exp (-(p.T * p.z ^ 2))

theorem OvPt.exp_eq (p : OvPt) : p.exp = p.exp₂ * Real.exp (-(p.W * p.y ^ 2)) := by
  unfold OvPt.exp OvPt.exp₂; ring

/-- The core density of an exponent vector, with a change `s` of the exponent of `V`. -/
@[expose] noncomputable def ovCoreE (e : List ℤ) (s : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ovCore ((e.getD 0 0 - e.getD 1 0 - e.getD 2 0 - e.getD 3 0 - e.getD 4 0 - e.getD 5 0 : ℤ) / 12 +
      s) ((e.getD 5 0 : ℤ) / 12) ((e.getD 1 0 : ℤ) / 12) ((e.getD 2 0 : ℤ) / 12)
    ((e.getD 3 0 : ℤ) / 12)
    ((e.getD 4 0 : ℤ) / 12) x.1 x.2

/-- The block density of three exponents, with a change `s` of the first one. -/
@[expose] noncomputable def ovSepE (e : List ℤ) (i : ℕ) (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  sepBlock ((e.getD i 0 : ℤ) / 12 + s) ((e.getD (i + 1) 0 : ℤ) / 12) ((e.getD (i + 2) 0 : ℤ) / 12)
    x.1 x.2

theorem measurable_ovCoreE (e : List ℤ) (s : ℝ) : Measurable (ovCoreE e s) :=
  measurable_ovCore _ _ _ _ _ _

theorem measurable_ovSepE (e : List ℤ) (i : ℕ) (s : ℝ) : Measurable (ovSepE e i s) :=
  measurable_sepBlock _ _ _

private theorem rpow_log {x : ℝ} (hx : 0 < x) (n : ℤ) :
    x ^ ((n : ℝ) / 12) = Real.exp (n * (Real.log x / 12)) := by
  rw [Real.rpow_def_of_pos hx]; congr 1; ring

/-- **A monomial times the exponential is a product of block densities.** -/
theorem ovMon_mul_exp {e : List ℤ} (he : e.length = 12) {p q r t : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2)
    (hq : 0 < q.1 ∧ 0 < q.2) (hr : 0 < r.1 ∧ 0 < r.2) (ht : 0 < t.1 ∧ 0 < t.2) (s s' s'' : ℝ) :
    ovMon e (ovPtMk p q r t).log * (ovPtMk p q r t).exp *
      ((ovPtMk p q r t).V ^ s * (ovPtMk p q r t).W ^ s' * (ovPtMk p q r t).T ^ s'') =
      ovCoreE e s (p, q) * ovSepE e 6 s' r * ovSepE e 9 s'' t := by
  match e, he with
  | [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11], _ =>
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨r1, r2⟩ := r; obtain ⟨t1, t2⟩ := t
  obtain ⟨a1, a4⟩ := hp; obtain ⟨a5, a6⟩ := hq; obtain ⟨a2, a7⟩ := hr; obtain ⟨a0, a3⟩ := ht
  simp only at a0 a1 a2 a3 a4 a5 a6 a7
  have hS : 0 < p2 + (q1 + q2) := by positivity
  have hV : 0 < p1 + (p2 + (q1 + q2)) := by positivity
  have hW : 0 < r1 + r2 := by positivity
  have hT : 0 < t1 + t2 := by positivity
  have eX : p2 / (p1 + (p2 + (q1 + q2))) + (q1 / (p1 + (p2 + (q1 + q2))) +
      q2 / (p1 + (p2 + (q1 + q2)))) = (p2 + (q1 + q2)) / (p1 + (p2 + (q1 + q2))) := by ring
  have ey : 1 - r2 / (r1 + r2) = r1 / (r1 + r2) := by field_simp; ring
  have ez : 1 - t2 / (t1 + t2) = t1 / (t1 + t2) := by field_simp; ring
  simp only [ovMon, ovDot, OvPt.log, OvPt.exp, ovPtMk, Real.exp_add, eX, ey, ez, add_zero,
    ovCoreE, ovSepE, List.getD_cons_zero, List.getD_cons_succ, ovCore, sepBlock]
  rw [← rpow_log hV, ← rpow_log (by positivity), ← rpow_log (by positivity),
    ← rpow_log (by positivity), ← rpow_log (by positivity), ← rpow_log (by positivity),
    ← rpow_log hW, ← rpow_log (by positivity), ← rpow_log (by positivity), ← rpow_log hT,
    ← rpow_log (by positivity), ← rpow_log (by positivity)]
  rw [Real.div_rpow a1.le hV.le, Real.div_rpow a4.le hV.le, Real.div_rpow a5.le hV.le,
    Real.div_rpow a6.le hV.le, Real.div_rpow hS.le hV.le, Real.rpow_add hV, Real.rpow_add hW,
    Real.rpow_add hT]
  have ee : (p1 + (p2 + (q1 + q2))) * ((p2 + (q1 + q2)) / (p1 + (p2 + (q1 + q2)))) ^ 2 =
      (p2 + (q1 + q2)) ^ 2 / (p1 + (p2 + (q1 + q2))) := by field_simp
  have eV : (p1 + (p2 + (q1 + q2))) ^ (((e0 - e1 - e2 - e3 - e4 - e5 : ℤ) : ℝ) / 12) =
      (p1 + (p2 + (q1 + q2))) ^ ((e0 : ℝ) / 12) / (p1 + (p2 + (q1 + q2))) ^ ((e1 : ℝ) / 12) /
      (p1 + (p2 + (q1 + q2))) ^ ((e2 : ℝ) / 12) / (p1 + (p2 + (q1 + q2))) ^ ((e3 : ℝ) / 12) /
      (p1 + (p2 + (q1 + q2))) ^ ((e4 : ℝ) / 12) / (p1 + (p2 + (q1 + q2))) ^ ((e5 : ℝ) / 12) := by
    simp only [← Real.rpow_sub hV]; congr 1; push_cast; ring
  rw [ee, eV]
  ring

/-! ### The linear conditions -/

/-- The conditions on the core exponents. -/
@[expose] def ovOkCore (e : List ℤ) : Bool :=
  decide (0 < 12 + e.getD 1 0) && (decide (0 < 12 + e.getD 2 0) &&
    (decide (0 < 12 + e.getD 3 0) && (decide (0 < 12 + e.getD 4 0) &&
      (decide (0 < 48 + e.getD 0 0) &&
        decide (60 + 2 * e.getD 0 0 < e.getD 2 0 + e.getD 3 0 + e.getD 4 0 + e.getD 5 0)))))

/-- The conditions on three block exponents. -/
@[expose] def ovOkSep (e : List ℤ) (i : ℕ) : Bool :=
  decide (0 < 24 + e.getD i 0) && (decide (0 < 12 + e.getD (i + 2) 0) &&
    decide (36 + 2 * e.getD i 0 < e.getD (i + 1) 0))

/-- The exponent vector of the core mass of a sector. -/
@[expose] def ovPairV : ℕ → List ℤ
  | 0 => [1, 1, 0, 1]
  | 1 => [1, 1, 0, 0, 1]
  | 2 => [1, 0, 1, 1]
  | _ => [1, 0, 1, 0, 1]

/-- The conditions for the shifted form. -/
@[expose] def ovOkS (e : List ℤ) : Bool :=
  Nat.beq e.length 12 && (ovOkCore e && (ovOkSep e 6 && ovOkSep e 9))

/-- The conditions for the direct form in the sector `k`, with `κ / 12` powers of the last block. -/
@[expose] def ovOkD (k κ : ℕ) (e : List ℤ) : Bool :=
  Nat.beq e.length 12 && (Nat.ble κ 36 &&
    (ovOkCore (ovAdd e (ovSmul (36 - (κ : ℤ)) (ovPairV k))) &&
      (ovOkSep (ovAdd e [0, 0, 0, 0, 0, 0, 0, 0, 0, κ]) 9 && (decide (e.getD 6 0 = 0) &&
        (decide (0 ≤ e.getD 7 0) && decide (0 ≤ e.getD 8 0))))))

private theorem cast_lt' {a b : ℤ} (h : a < b) : (a : ℝ) + 1 ≤ b := by exact_mod_cast h

theorem ovSepE_finite {e : List ℤ} {i : ℕ} (h : ovOkSep e i = true) {s : ℝ} (hs : |s| ≤ 1 / 32) :
    ∫⁻ r, ENNReal.ofReal (ovSepE e i s r) ∂ovQ < ∞ := by
  simp only [ovOkSep, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := cast_lt' h1; have h2 := cast_lt' h2; have h3 := cast_lt' h3
  push_cast at h1 h2 h3
  have := abs_le.1 hs
  rw [ovQ_lintegral (measurable_ovSepE e i s).ennreal_ofReal]
  exact sepBlock_lintegral_lt_top (by linarith) (by linarith) (by linarith)

theorem ovCoreE_finite {e : List ℤ} (h : ovOkCore e = true) {s : ℝ} (hs : |s| ≤ 1 / 32) :
    ∫⁻ p, ∫⁻ q, ENNReal.ofReal (ovCoreE e s (p, q)) ∂ovQ ∂ovQ < ∞ := by
  simp only [ovOkCore, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h1 := cast_lt' h1; have h2 := cast_lt' h2; have h3 := cast_lt' h3
  have h4 := cast_lt' h4; have h5 := cast_lt' h5; have h6 := cast_lt' h6
  push_cast at h1 h2 h3 h4 h5 h6
  have := abs_le.1 hs
  exact ovCore_lintegral_lt_top (by linarith) (by linarith) (by linarith) (by linarith)
    (by push_cast; linarith) (by push_cast; linarith)

/-- The core mass of a sector as a function of the core. -/
@[expose] noncomputable def ovMass (k : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (match k with
    | 0 => x.1.1 * x.2.1 | 1 => x.1.1 * x.2.2 | 2 => x.1.2 * x.2.1 | _ => x.1.2 * x.2.2) /
    (x.1.1 + (x.1.2 + (x.2.1 + x.2.2)))

theorem measurable_ovMass (k : ℕ) : Measurable (ovMass k) := by
  rcases k with _ | _ | _ | k <;> unfold ovMass <;> fun_prop

theorem ovMass_pos (k : ℕ) {p q : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) (hq : 0 < q.1 ∧ 0 < q.2) :
    0 < ovMass k (p, q) := by
  obtain ⟨a1, a4⟩ := hp; obtain ⟨a5, a6⟩ := hq
  rcases k with _ | _ | _ | k <;> simp only [ovMass] <;> positivity

theorem ovPt_pair (k : ℕ) {p q : ℝ × ℝ} (r t : ℝ × ℝ) (hp : 0 < p.1 ∧ 0 < p.2)
    (hq : 0 < q.1 ∧ 0 < q.2) : (ovPtMk p q r t).pair k = ovMass k (p, q) := by
  obtain ⟨a1, a4⟩ := hp; obtain ⟨a5, a6⟩ := hq
  rcases k with _ | _ | _ | k <;> simp only [ovMass, OvPt.pair, ovPtMk] <;> field_simp

private theorem core_mul {P Q e₁ e₄ e₅ e₆ m : ℝ} {p q : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2)
    (hq : 0 < q.1 ∧ 0 < q.2) :
    ovCore P Q e₁ e₄ e₅ e₆ p q * ovMass 0 (p, q) ^ m =
        ovCore (P - m) Q (e₁ + m) e₄ (e₅ + m) e₆ p q ∧
      ovCore P Q e₁ e₄ e₅ e₆ p q * ovMass 1 (p, q) ^ m =
        ovCore (P - m) Q (e₁ + m) e₄ e₅ (e₆ + m) p q ∧
      ovCore P Q e₁ e₄ e₅ e₆ p q * ovMass 2 (p, q) ^ m =
        ovCore (P - m) Q e₁ (e₄ + m) (e₅ + m) e₆ p q ∧
      ovCore P Q e₁ e₄ e₅ e₆ p q * ovMass 3 (p, q) ^ m =
        ovCore (P - m) Q e₁ (e₄ + m) e₅ (e₆ + m) p q := by
  obtain ⟨a1, a4⟩ := hp; obtain ⟨a5, a6⟩ := hq
  have hV : 0 < p.1 + (p.2 + (q.1 + q.2)) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ovMass, ovCore] <;>
    rw [Real.div_rpow (by positivity) hV.le, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_sub hV, Real.rpow_add (by assumption), Real.rpow_add (by assumption)] <;> ring

/-- The core integral of the direct form. -/
theorem ovCoreE_pair_finite {e : List ℤ} (he : e.length = 12) {k : ℕ} {n : ℤ}
    (h : ovOkCore (ovAdd e (ovSmul n (ovPairV k))) = true) {s s' : ℝ} (hs : |s| ≤ 1 / 96)
    (hs' : |s'| ≤ 1 / 96) : ∫⁻ p, ∫⁻ q, ENNReal.ofReal (ovCoreE e s (p, q) *
      ovMass k (p, q) ^ ((n : ℝ) / 12 + s')) ∂ovQ ∂ovQ < ∞ := by
  match e, he with
  | [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11], _ =>
  have a := abs_le.1 hs; have b := abs_le.1 hs'
  have key : ∃ P Q f₁ f₄ f₅ f₆ : ℝ, (-1 < f₁ ∧ -1 < f₄ ∧ -1 < f₅ ∧ -1 < f₆ ∧
      0 < P + Q + f₁ + f₄ + f₅ + f₆ + 4 ∧
      0 < -(2 * P + Q + 2 * f₁ + f₄ + f₅ + f₆ + 5)) ∧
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
  refine lt_of_le_of_lt ?_ (ovCore_lintegral_lt_top c1 c2 c3 c4 c5 c6)
  exact lintegral_mono_ae (ovQ_ae.mono fun p hp => lintegral_mono_ae (ovQ_ae.mono fun q hq => by
    rw [hk p q hp hq]))

/-! ### The two majorants -/

/-- A family of points whose two outer blocks are shifted parameters. -/
structure OvShape (pt : (Fin 8 → ℝ) → OvPt) : Prop where
  shift : ∃ (τ₂ τ₇ : ℝ × ℝ → ℝ × ℝ → ℝ) (τ₀ τ₃ : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ), ∀ p q r t : ℝ × ℝ,
    0 < p.1 ∧ 0 < p.2 → 0 < q.1 ∧ 0 < q.2 → 0 < r.1 ∧ 0 < r.2 → 0 < t.1 ∧ 0 < t.2 →
      (0 ≤ τ₂ p q ∧ 0 ≤ τ₇ p q ∧ 0 ≤ τ₀ p q r ∧ 0 ≤ τ₃ p q r) ∧ pt (ovMk (p, q, r, t)) =
        ovPtMk p q (r.1 + τ₂ p q, r.2 + τ₇ p q) (t.1 + τ₀ p q r, t.2 + τ₃ p q r)
  V : Measurable fun α => (pt α).V
  x₁ : Measurable fun α => (pt α).x₁
  x₄ : Measurable fun α => (pt α).x₄
  x₅ : Measurable fun α => (pt α).x₅
  x₆ : Measurable fun α => (pt α).x₆
  W : Measurable fun α => (pt α).W
  y : Measurable fun α => (pt α).y
  T : Measurable fun α => (pt α).T
  z : Measurable fun α => (pt α).z

/-- The three small changes of exponents. -/
@[expose] noncomputable def ovTilt (s : ℝ × ℝ × ℝ) (v w t : ℝ) : ℝ :=
  v ^ s.1 * w ^ s.2.1 * t ^ s.2.2

/-- The changes of exponents which are allowed. -/
@[expose] def OvSmall (s : ℝ × ℝ × ℝ) : Prop := |s.1| ≤ 1 / 96 ∧ |s.2.1| ≤ 1 / 96 ∧ |s.2.2| ≤ 1 / 96

/-- The shifted majorant. -/
@[expose] noncomputable def ovMajS (pt : (Fin 8 → ℝ) → OvPt) (e : List ℤ) (s : ℝ × ℝ × ℝ)
    (α : Fin 8 → ℝ) : ℝ :=
  ovMon e (pt α).log * (pt α).exp * ovTilt s (pt α).V (pt α).W (pt α).T

open Classical in
/-- The direct majorant in the sector `k`. -/
@[expose] noncomputable def ovMajD (pt : (Fin 8 → ℝ) → OvPt) (k : ℕ) (e : List ℤ) (s : ℝ × ℝ × ℝ)
    (α : Fin 8 → ℝ) : ℝ :=
  if α 2 + α 7 ≤ 8 * (pt α).pair k ∧ α 2 + α 7 ≤ (pt α).T then
    α 7 * (ovMon e (pt α).log * (pt α).exp₂ * ovTilt s (pt α).V ((pt α).pair k) (pt α).T)
  else 0

section

variable {pt : (Fin 8 → ℝ) → OvPt} (H : OvShape pt)
include H

theorem measurable_ovMon (e : List ℤ) : Measurable fun α => ovMon e (pt α).log := by
  have h1 := H.V; have h2 := H.x₁; have h3 := H.x₄; have h4 := H.x₅; have h5 := H.x₆
  have h6 := H.W; have h7 := H.y; have h8 := H.T; have h9 := H.z
  have key : ∀ (L : List ((Fin 8 → ℝ) → ℝ)) (e : List ℤ), (∀ l ∈ L, Measurable l) →
      Measurable fun α => ovDot e (L.map fun l => l α) := by
    intro L
    induction L with
    | nil => intro e _; cases e <;> simp [ovDot]
    | cons l L ih =>
      intro e hL
      cases e with
      | nil => simp [ovDot]
      | cons a e =>
        simp only [List.map_cons, ovDot]
        exact ((hL l List.mem_cons_self).const_mul _).add
          (ih e fun l' h' => hL l' (List.mem_cons_of_mem _ h'))
  refine Real.measurable_exp.comp ?_
  refine key [fun α => Real.log (pt α).V / 12, fun α => Real.log (pt α).x₁ / 12,
    fun α => Real.log (pt α).x₄ / 12, fun α => Real.log (pt α).x₅ / 12,
    fun α => Real.log (pt α).x₆ / 12,
    fun α => Real.log ((pt α).x₄ + ((pt α).x₅ + (pt α).x₆)) / 12, fun α => Real.log (pt α).W / 12,
    fun α => Real.log (pt α).y / 12, fun α => Real.log (1 - (pt α).y) / 12,
    fun α => Real.log (pt α).T / 12, fun α => Real.log (pt α).z / 12,
    fun α => Real.log (1 - (pt α).z) / 12] e ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro l (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> fun_prop

theorem measurable_ovExp : Measurable fun α => (pt α).exp := by
  have h1 := H.V; have h3 := H.x₄; have h4 := H.x₅; have h5 := H.x₆
  have h6 := H.W; have h7 := H.y; have h8 := H.T; have h9 := H.z
  unfold OvPt.exp; fun_prop

theorem measurable_ovExp₂ : Measurable fun α => (pt α).exp₂ := by
  have h1 := H.V; have h3 := H.x₄; have h4 := H.x₅; have h5 := H.x₆
  have h8 := H.T; have h9 := H.z
  unfold OvPt.exp₂; fun_prop

theorem measurable_ovPair (k : ℕ) : Measurable fun α => (pt α).pair k := by
  have h1 := H.V; have h2 := H.x₁; have h3 := H.x₄; have h4 := H.x₅; have h5 := H.x₆
  rcases k with _ | _ | _ | k <;> simp only [OvPt.pair] <;> fun_prop

/-- **The shifted majorant is integrable.** -/
theorem ovMajS_integrable {e : List ℤ} (he : ovOkS e = true) {s : ℝ × ℝ × ℝ} (hs : OvSmall s) :
    IntegrableOn (ovMajS pt e s) ovOrth := by
  simp only [ovOkS, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h3, h4⟩ := he
  have hl : e.length = 12 := Nat.eq_of_beq_eq_true h1
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨τ₂, τ₇, τ₀, τ₃, hτ⟩ := H.shift
  have hm : Measurable (ovMajS pt e s) := by
    have h1 := measurable_ovMon H e; have h2 := measurable_ovExp H
    have h3 := H.V; have h4 := H.W; have h5 := H.T
    unfold ovMajS ovTilt; fun_prop
  refine ov_integrable_shift (τ₂ := τ₂) (τ₇ := τ₇) (τ₀ := τ₀) (τ₃ := τ₃) hm
    (measurable_ovCoreE e s.1).ennreal_ofReal (measurable_ovSepE e 6 s.2.1).ennreal_ofReal
    (measurable_ovSepE e 9 s.2.2).ennreal_ofReal
    (ovCoreE_finite h2 (s1.trans (by norm_num))) (ovSepE_finite h3 (s2.trans (by norm_num)))
    (ovSepE_finite h4 (s3.trans (by norm_num))) fun p q r t hp hq hr ht => ?_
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

/-- **The direct majorant is integrable.** -/
theorem ovMajD_integrable {k κ : ℕ} {e : List ℤ} (he : ovOkD k κ e = true) {s : ℝ × ℝ × ℝ}
    (hs : OvSmall s) : IntegrableOn (ovMajD pt k e s) ovOrth := by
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
  have fin1 := ovCoreE_pair_finite hl h2 s1 s2
  refine ov_integrable_direct (τ₀ := τ₀) (τ₃ := τ₃) hm
    (F := fun x => ENNReal.ofReal (ovCoreE e s.1 x * ovMass k x ^ s.2.1))
    (h := fun x => ENNReal.ofReal (ovSepE e 9 s.2.2 x)) (by fun_prop) (by fun_prop)
    (M := fun x => 8 * ovMass k x) (by fun_prop) (κ := κ / 12) (by positivity) (by linarith)
    ?_ ?_ fun p q r t hp hq hr ht hG => ?_
  · refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top
      (ENNReal.ofReal_lt_top (r := (8 : ℝ) ^ (3 - (κ : ℝ) / 12))) fin1)
    have m2 : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (ovCoreE e s.1 x *
      ovMass k x ^ (((36 - (κ : ℤ) : ℤ) : ℝ) / 12 + s.2.1)) := by fun_prop
    rw [← lintegral_const_mul _ m2.lintegral_prod_right']
    refine lintegral_mono_ae (ovQ_ae.mono fun p hp => ?_)
    have m3 : Measurable fun q => ENNReal.ofReal (ovCoreE e s.1 (p, q) *
        ovMass k (p, q) ^ (((36 - (κ : ℤ) : ℤ) : ℝ) / 12 + s.2.1)) :=
      m2.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul _ m3]
    refine lintegral_mono_ae (ovQ_ae.mono fun q hq => ?_)
    have hM := ovMass_pos k hp hq
    have n1 : 0 ≤ ovCoreE e s.1 (p, q) := by
      obtain ⟨a1, a4⟩ := hp; obtain ⟨a5, a6⟩ := hq
      unfold ovCoreE ovCore; positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      max_eq_left (by positivity), Real.mul_rpow (by norm_num) hM.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have : ((36 - (κ : ℤ) : ℤ) : ℝ) / 12 + s.2.1 = s.2.1 + (3 - (κ : ℝ) / 12) := by
      push_cast; ring
    rw [this, Real.rpow_add hM]; ring
  · refine lt_of_le_of_lt ?_ (ovSepE_finite h3 (s3.trans (by norm_num)))
    refine lintegral_mono_ae (ovQ_ae.mono fun t ht => ?_)
    have hT : 0 < t.1 + t.2 := add_pos ht.1 ht.2
    have n0 : 0 ≤ ovSepE e 9 s.2.2 t := sepBlock_nonneg _ _ _ ht.1 ht.2
    rw [← ENNReal.ofReal_mul n0]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    match e, hl with
    | [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11], _ =>
    have ea : ∀ i j : ℤ, Int.add i j = i + j := fun i j => rfl
    simp only [ovSepE, ovAdd, List.getD_cons_zero, List.getD_cons_succ, sepBlock, ea]
    have : ((e9 + κ : ℤ) : ℝ) / 12 + s.2.2 = ((e9 : ℝ) / 12 + s.2.2) + (κ : ℝ) / 12 := by
      push_cast; ring
    rw [this, Real.rpow_add hT _ ((κ : ℝ) / 12)]; ring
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

end

end QED.ThreeLoopE.SetEOv
