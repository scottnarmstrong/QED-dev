/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionIdentity
import QED.FourLoop.SetFourA.Num.ReductionCheckRoot
import QED.FourLoop.SetFourA.Num.ReductionFluxRoot
import QED.FourLoop.SetFourA.Num.ReductionCheckAngle
import QED.FourLoop.SetFourA.Num.ReductionFluxAngle
import QED.FourLoop.SetFourA.Num.ReductionCheckRest
import QED.FourLoop.SetFourA.Num.ReductionFluxRest
import Mathlib.Tactic.FieldSimp

/-!
# The loop integrals in terms of five functions

For `a, b, c > 0` with positive `gram a b c`:

* `integral_rootFun`, `integral_angleFun`: the integrals over the triangle of the sums which
  multiply a root and an angle term are combinations of the integral of `1 / D`, the three
  integrals `edgeInt` and `1`, with explicit polynomials as coefficients;
* `integral_restFun`: the integral of the rational rest is zero.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-- The sum of the twelve products of a coefficient and a loop integrand. -/
noncomputable def loopSum (k : ℝ → ℝ → ℝ → Fin 12 → ℝ) (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  ∑ i, k s₁ s₂ ((s₁ + s₂ - s₃) / 2) i * loopStd s₁ s₂ s₃ x y i

/-- The coefficients of the angle term, with those in `partA`, `partB`, `partO`. -/
noncomputable def certT (s₁ s₂ g : ℝ) (i : Fin 12) : ℝ :=
  certX s₁ s₂ g i - 2 * s₂ * certA s₁ s₂ g i - 2 * s₁ * certB s₁ s₂ g i -
    s₁ * s₂ * certO s₁ s₂ g i

/-- The sum which multiplies the root of the first length. -/
noncomputable def rootFun (a b c x y : ℝ) : ℝ :=
  loopSum certA a b c x y + loopSum certB b a c y x +
    (loopSum certA a c b (1 - x - y) y + loopSum certB c a b y (1 - x - y))

/-- The sum which multiplies the angle term of the first two lengths. -/
noncomputable def angleFun (a b c x y : ℝ) : ℝ := loopSum certT a b c x y + loopSum certT b a c y x

/-- The sum which multiplies `1`. -/
noncomputable def restFun (a b c x y : ℝ) : ℝ :=
  loopSum certO a b c x y + loopSum certO b a c y x +
    (loopSum certO a c b (1 - x - y) y + loopSum certO c a b y (1 - x - y)) +
    (loopSum certO b c a (1 - x - y) x + loopSum certO c b a x (1 - x - y))

theorem loopSum_certT (s₁ s₂ s₃ x y : ℝ) : loopSum certT s₁ s₂ s₃ x y =
    loopSum certX s₁ s₂ s₃ x y - 2 * s₂ * loopSum certA s₁ s₂ s₃ x y -
      2 * s₁ * loopSum certB s₁ s₂ s₃ x y - s₁ * s₂ * loopSum certO s₁ s₂ s₃ x y := by
  simp only [loopSum, Finset.mul_sum, ← Finset.sum_sub_distrib, certT]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The numerators -/

variable {a b c x y : ℝ}

private theorem ev_orderE {e : StdExpr} {k : ℝ → ℝ → ℝ → Fin 12 → ℝ}
    (hp : plain (Cert.sumE (e Cert.s₁ Cert.s₂ Cert.g Cert.x Cert.y)) = true) (v : ℕ → ℝ)
    {s₁ s₂ g X Y : Expr} {S₃ : ℝ} (hg : 2 * ev v g = ev v s₁ + ev v s₂ - S₃)
    (he : ∀ i, StdEq (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.s₁ Cert.s₂ Cert.g Cert.x Cert.y
      e k i) :
    ev v (orderE e s₁ s₂ g X Y) = 256 * (ev v s₁ ^ 3 * ev v s₂ ^ 3 * S₃) *
      loopSum k (ev v s₁) (ev v s₂) S₃ (ev v X) (ev v Y) *
        denA S₃ (ev v s₁) (ev v s₂) (ev v X) (ev v Y) ^ 3 := by
  have hs : ev v s₁ + ev v s₂ - 2 * ev v g = S₃ := by linarith
  have hh : (ev v s₁ + ev v s₂ - S₃) / 2 = ev v g := by linarith
  have h1 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.s₁ = ev v s₁ := by
    simp [Cert.s₁, CertExpr.ev, orderVar]
  have h2 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.s₂ = ev v s₂ := by
    simp [Cert.s₂, CertExpr.ev, orderVar]
  have h3 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.g = ev v g := by
    simp [Cert.g, CertExpr.ev, orderVar]
  have h4 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.x = ev v X := by
    simp [Cert.x, CertExpr.ev, orderVar]
  have h5 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.y = ev v Y := by
    simp [Cert.y, CertExpr.ev, orderVar]
  simp only [StdEq, h1, h2, h3, h4, h5, hs] at he
  rw [orderE, ev_ofCert _ _ hp, loopSum, hh]
  simp only [Cert.sumE, CertExpr.ev_add', he, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, Fin.reduceSucc]
  ring

private theorem ev_order {s₁ s₂ g X Y : Expr} {S₃ : ℝ} (v : ℕ → ℝ)
    (hg : 2 * ev v g = ev v s₁ + ev v s₂ - S₃) (h1 : ev v s₁ ≠ 0) (h2 : ev v s₂ ≠ 0) (h3 : S₃ ≠ 0)
    (hD : denA S₃ (ev v s₁) (ev v s₂) (ev v X) (ev v Y) ≠ 0) :
    let N := 256 * (ev v s₁ ^ 3 * ev v s₂ ^ 3 * S₃)
    let L (k : ℝ → ℝ → ℝ → Fin 12 → ℝ) := loopSum k (ev v s₁) (ev v s₂) S₃ (ev v X) (ev v Y)
    let D := denA S₃ (ev v s₁) (ev v s₂) (ev v X) (ev v Y)
    ev v (orderE stdExprX s₁ s₂ g X Y) = N * L certX * D ^ 3 ∧
    ev v (orderE stdExprA s₁ s₂ g X Y) = N * L certA * D ^ 3 ∧
    ev v (orderE stdExprB s₁ s₂ g X Y) = N * L certB * D ^ 3 ∧
    ev v (orderE stdExprO s₁ s₂ g X Y) = N * L certO * D ^ 3 ∧
    ev v (angleE s₁ s₂ g X Y) = N * L certT * D ^ 3 := by
  have hs : ev v s₁ + ev v s₂ - 2 * ev v g = S₃ := by linarith
  have e1 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.s₁ = ev v s₁ := by
    simp [Cert.s₁, CertExpr.ev, orderVar]
  have e2 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.s₂ = ev v s₂ := by
    simp [Cert.s₂, CertExpr.ev, orderVar]
  have e3 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.g = ev v g := by
    simp [Cert.g, CertExpr.ev, orderVar]
  have e4 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.x = ev v X := by
    simp [Cert.x, CertExpr.ev, orderVar]
  have e5 : CertExpr.ev (fun j => ev v (orderVar s₁ s₂ g X Y j)) Cert.y = ev v Y := by
    simp [Cert.y, CertExpr.ev, orderVar]
  have t1 := h1
  have t2 := h2
  have t3 := h3
  rw [← hs] at t3
  rw [← hs] at hD
  rw [← e1] at t1
  rw [← e2] at t2
  rw [← e1, ← e2, ← e3] at t3
  rw [← e1, ← e2, ← e3, ← e4, ← e5] at hD
  have rX := ev_orderE (e := stdExprX) (by decide +kernel) v hg (ev_stdExprX t1 t2 t3 hD)
  have rA := ev_orderE (e := stdExprA) (by decide +kernel) v hg (ev_stdExprA t1 t2 t3 hD)
  have rB := ev_orderE (e := stdExprB) (by decide +kernel) v hg (ev_stdExprB t1 t2 t3 hD)
  have rO := ev_orderE (e := stdExprO) (by decide +kernel) v hg (ev_stdExprO t1 t2 t3 hD)
  refine ⟨rX, rA, rB, rO, ?_⟩
  simp only [angleE, ev_sub, ev_mul, ev_int, rX, rA, rB, rO, loopSum_certT]
  push_cast
  ring

private theorem ev_gC : 2 * ev (point a b c x y) gC = a + b - c := by simp [gC, point]; ring
private theorem ev_gB : 2 * ev (point a b c x y) gB = a + c - b := by simp [gB, point]; ring
private theorem ev_gA : 2 * ev (point a b c x y) gA = b + c - a := by simp [gA, point]; ring

/-- The denominators of the six orders are equal. -/
theorem denA_orders (a b c x y : ℝ) : denA c b a y x = denA c a b x y ∧
    denA b a c (1 - x - y) y = denA c a b x y ∧ denA b c a y (1 - x - y) = denA c a b x y ∧
    denA a b c (1 - x - y) x = denA c a b x y ∧ denA a c b x (1 - x - y) = denA c a b x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [denA] <;> ring

theorem ev_nums (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hD : denA c a b x y ≠ 0) :
    ev (point a b c x y) rootNum =
      256 * (a ^ 3 * b ^ 3 * c ^ 3) * rootFun a b c x y * denA c a b x y ^ 3 ∧
    ev (point a b c x y) angleNum =
      256 * (a ^ 3 * b ^ 3 * c) * angleFun a b c x y * denA c a b x y ^ 3 ∧
    ev (point a b c x y) restNum =
      256 * (a ^ 3 * b ^ 3 * c ^ 3) * restFun a b c x y * denA c a b x y ^ 3 := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := denA_orders a b c x y
  have o1 := ev_order (s₁ := eA) (s₂ := eB) (g := gC) (X := eX) (Y := eY) (S₃ := c)
    (point a b c x y) (by simp [ev_gC]) (by simpa using ha.ne') (by simpa using hb.ne') hc.ne'
    (by simpa using hD)
  have o2 := ev_order (s₁ := eB) (s₂ := eA) (g := gC) (X := eY) (Y := eX) (S₃ := c)
    (point a b c x y) (by simp [ev_gC]; ring) (by simpa using hb.ne') (by simpa using ha.ne')
    hc.ne' (by simpa [d1] using hD)
  have o3 := ev_order (s₁ := eA) (s₂ := eC) (g := gB) (X := eZ) (Y := eY) (S₃ := b)
    (point a b c x y) (by simp [ev_gB]) (by simpa using ha.ne') (by simpa using hc.ne') hb.ne'
    (by simpa [d2] using hD)
  have o4 := ev_order (s₁ := eC) (s₂ := eA) (g := gB) (X := eY) (Y := eZ) (S₃ := b)
    (point a b c x y) (by simp [ev_gB]; ring) (by simpa using hc.ne') (by simpa using ha.ne')
    hb.ne' (by simpa [d3] using hD)
  have o5 := ev_order (s₁ := eB) (s₂ := eC) (g := gA) (X := eZ) (Y := eX) (S₃ := a)
    (point a b c x y) (by simp [ev_gA]) (by simpa using hb.ne') (by simpa using hc.ne') ha.ne'
    (by simpa [d4] using hD)
  have o6 := ev_order (s₁ := eC) (s₂ := eB) (g := gA) (X := eX) (Y := eZ) (S₃ := a)
    (point a b c x y) (by simp [ev_gA]; ring) (by simpa using hc.ne') (by simpa using hb.ne')
    ha.ne' (by simpa [d5] using hD)
  simp only [ev_eA, ev_eB, ev_eC, ev_eX, ev_eY, ev_eZ, d1, d2, d3, d4, d5] at o1 o2 o3 o4 o5 o6
  refine ⟨?_, ?_, ?_⟩
  · simp only [rootNum, rootFun, ev_add, ev_mul, ev_pow, ev_eB, ev_eC, o1, o2, o3, o4]
    ring
  · simp only [angleNum, angleFun, ev_add, o1, o2]
    ring
  · simp only [restNum, restFun, ev_add, ev_mul, ev_pow, ev_eA, ev_eB, ev_eC, o1, o2, o3, o4, o5,
      o6]
    ring

/-! ### The integrals -/

theorem ev_eGram : ev (point a b c x y) eGram = gram a b c := by
  simp [eGram, gram]; ring

theorem ev_eCub : ev (point a b c x y) eCub = gram a b c + a * b * c := by
  simp [eCub, ev_eGram]

/-- The value of a coefficient of the certificate at the squared sides `a, b, c`. -/
noncomputable def coef (t : Piece) (a b c : ℝ) : ℝ := ev (point a b c 0 0) (pieceE t)

/-- The sum of two integrable functions. -/
theorem integrableOn_add {f g : ℝ × ℝ → ℝ} (hf : IntegrableOn f tri) (hg : IntegrableOn g tri) :
    IntegrableOn (fun p => f p + g p) tri := hf.add hg

private theorem integral_cert (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {F : ℝ → ℝ → ℝ} {P Q : Expr}
    {m₀ m₁ m₂ m₃ m₄ : Expr} {K μ₀ μ₁ μ₂ μ₃ μ₄ : ℝ}
    (hF : ∀ p ∈ tri, K * F p.1 p.2 * denA c a b p.1 p.2 ^ 3 =
      ev (point a b c p.1 p.2) (divE 2 P Q + baseSum m₀ m₁ m₂ m₃ m₄))
    (hX : ∀ v : ℕ → ℝ, ev v (fluxX P) = 0) (hY : ∀ v : ℕ → ℝ, ev v (fluxY Q) = 0)
    (hZ : ∀ v : ℕ → ℝ, ev v (fluxZ P Q) = 0)
    (h0 : ∀ x y, ev (point a b c x y) m₀ = μ₀) (h1 : ∀ x y, ev (point a b c x y) m₁ = μ₁)
    (h2 : ∀ x y, ev (point a b c x y) m₂ = μ₂) (h3 : ∀ x y, ev (point a b c x y) m₃ = μ₃)
    (h4 : ∀ x y, ev (point a b c x y) m₄ = μ₄) :
    K * ∫ p in tri, F p.1 p.2 = μ₀ * (∫ p in tri, 1 / denA c a b p.1 p.2) + μ₁ * edgeInt a +
      μ₂ * edgeInt b + μ₃ * edgeInt c + μ₄ := by
  have hP := integral_field ha.le hb.le hc.le 2 hX hY hZ
  obtain ⟨b1, b2, b3⟩ := integral_base ha.le hb.le hc.le
  have i0 := integrableOn_ev ha.le hb.le hc.le (divE 2 P Q) 3
  have i1 := integrableOn_ev ha.le hb.le hc.le (baseE 0 1) 2
  have i2 := integrableOn_ev ha.le hb.le hc.le (baseE 1 0) 2
  have i3 := integrableOn_ev ha.le hb.le hc.le (baseE 0 0) 2
  have i4 : IntegrableOn (fun p : ℝ × ℝ => 1 / denA c a b p.1 p.2) tri := by
    simpa using integrableOn_ev ha.le hb.le hc.le (int 1) 1
  have i5 : IntegrableOn (fun _ : ℝ × ℝ => (2 : ℝ)) tri := by
    simpa using integrableOn_ev ha.le hb.le hc.le (int 2) 0
  have area : ∫ _p in tri, (2 : ℝ) = 1 := by
    rw [setIntegral_tri_interval i5]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp),
      integral_id]
    norm_num
  have e : ∀ p ∈ tri, K * F p.1 p.2 =
      ev (point a b c p.1 p.2) (divE 2 P Q) / denA c a b p.1 p.2 ^ 3 +
      (μ₀ * (1 / denA c a b p.1 p.2) +
      (μ₁ * (ev (point a b c p.1 p.2) (baseE 0 1) / denA c a b p.1 p.2 ^ 2) +
      (μ₂ * (ev (point a b c p.1 p.2) (baseE 1 0) / denA c a b p.1 p.2 ^ 2) +
      (μ₃ * (ev (point a b c p.1 p.2) (baseE 0 0) / denA c a b p.1 p.2 ^ 2) + μ₄ * 2)))) := by
    intro p hp
    have hD := (D_pos ha.le hb.le hc.le hp.1.le hp.2.1.le hp.2.2.le).ne'
    have h := hF p hp
    simp only [baseSum, ev_add, ev_mul, ev_pow, ev_eD, ev_int, h0, h1, h2, h3, h4] at h
    field_simp
    push_cast at h
    linear_combination h
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_tri e]
  have j3 := integrableOn_add (i3.const_mul μ₃) (i5.const_mul μ₄)
  have j2 := integrableOn_add (i2.const_mul μ₂) j3
  have j1 := integrableOn_add (i1.const_mul μ₁) j2
  have j0 := integrableOn_add (i4.const_mul μ₀) j1
  rw [integral_add i0 j0, integral_add (i4.const_mul μ₀) j1, integral_add (i1.const_mul μ₁) j2,
    integral_add (i2.const_mul μ₂) j3, integral_add (i3.const_mul μ₃) (i5.const_mul μ₄)]
  simp only [integral_const_mul, hP, b1, b2, b3, area]
  ring

private theorem coef_eq {t : Piece} (h : t.2.1 = 0 ∧ t.2.2.1 = 0) (x y : ℝ) :
    ev (point a b c x y) (pieceE t) = coef t a b c := by
  obtain ⟨⟨u₁, u₂, u₃, u₄, u₅⟩, i, j, p, n⟩ := t
  obtain ⟨rfl, rfl⟩ := h
  simp only [coef, pieceE, ev_mul, ev_pow, pow_zero, ev_eA, ev_eB, ev_eC, ev_eGram, ev_eCub]
  rfl

/-- **The integral which multiplies the root of the first length.** -/
theorem integral_rootFun (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 * (a ^ 4 * b ^ 3 * c ^ 3 * gram a b c ^ 2 * (gram a b c + a * b * c) ^ 2) *
        ∫ p in tri, rootFun a b c p.1 p.2 =
      coef baseRoot0 a b c * (∫ p in tri, 1 / denA c a b p.1 p.2) +
        coef baseRoot1 a b c * edgeInt a + coef baseRoot2 a b c * edgeInt b +
        coef baseRoot3 a b c * edgeInt c + coef baseRoot4 a b c := by
  refine integral_cert ha hb hc (P := fieldE xFieldRoot) (Q := fieldE yFieldRoot)
    (fun p hp => ?_) (fun v => ev_eq_zero root_fluxX v) (fun v => ev_eq_zero root_fluxY v)
    (fun v => ev_eq_zero root_fluxZ v) (coef_eq ⟨rfl, rfl⟩) (coef_eq ⟨rfl, rfl⟩)
    (coef_eq ⟨rfl, rfl⟩) (coef_eq ⟨rfl, rfl⟩) (coef_eq ⟨rfl, rfl⟩)
  have hD := (D_pos ha.le hb.le hc.le hp.1.le hp.2.1.le hp.2.2.le).ne'
  have h := root_check a b c p.1 p.2
  rw [rootId, ev_sub, ev_mul, ev_mul _ (int 256), ev_int, (ev_nums ha hb hc hD).1] at h
  simp only [ev_mul, ev_pow, ev_int, ev_eA, ev_eGram, ev_eCub] at h
  push_cast at h
  linear_combination h / 256

/-- **The integral which multiplies the angle term of the first two lengths.** -/
theorem integral_angleFun (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 * (a ^ 4 * b ^ 3 * c * gram a b c ^ 2 * (gram a b c + a * b * c)) *
        ∫ p in tri, angleFun a b c p.1 p.2 =
      coef baseAngle0 a b c * (∫ p in tri, 1 / denA c a b p.1 p.2) +
        coef baseAngle1 a b c * edgeInt a + coef baseAngle2 a b c * edgeInt b +
        coef baseAngle3 a b c * edgeInt c + coef baseAngle4 a b c := by
  refine integral_cert ha hb hc (P := fieldE xFieldAngle) (Q := fieldE yFieldAngle)
    (fun p hp => ?_) (fun v => ev_eq_zero angle_fluxX v) (fun v => ev_eq_zero angle_fluxY v)
    (fun v => ev_eq_zero angle_fluxZ v) (coef_eq ⟨rfl, rfl⟩) (coef_eq ⟨rfl, rfl⟩)
    (coef_eq ⟨rfl, rfl⟩) (coef_eq ⟨rfl, rfl⟩) (coef_eq ⟨rfl, rfl⟩)
  have hD := (D_pos ha.le hb.le hc.le hp.1.le hp.2.1.le hp.2.2.le).ne'
  have h := angle_check a b c p.1 p.2
  rw [angleId, ev_sub, ev_mul, ev_mul _ (int 256), ev_int, (ev_nums ha hb hc hD).2.1] at h
  simp only [ev_mul, ev_pow, ev_int, ev_eA, ev_eGram, ev_eCub] at h
  push_cast at h
  linear_combination h / 256

/-- **The rational rest integrates to zero.** -/
theorem integral_restFun (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ p in tri, restFun a b c p.1 p.2 = 0 := by
  have h := integral_cert ha hb hc (P := fieldE xFieldRest) (Q := fieldE yFieldRest)
    (F := restFun a b c) (K := 3 * (a ^ 4 * b ^ 3 * c ^ 3))
    (m₀ := int 0) (m₁ := int 0) (m₂ := int 0) (m₃ := int 0) (m₄ := int 0)
    (μ₀ := 0) (μ₁ := 0) (μ₂ := 0) (μ₃ := 0) (μ₄ := 0)
    (fun p hp => by
      have hD := (D_pos ha.le hb.le hc.le hp.1.le hp.2.1.le hp.2.2.le).ne'
      have h := rest_check a b c p.1 p.2
      rw [restId, ev_sub, ev_mul, ev_mul _ (int 256), ev_int, (ev_nums ha hb hc hD).2.2] at h
      simp only [ev_mul, ev_int, ev_eA] at h
      simp only [baseSum, ev_add, ev_mul, ev_int]
      push_cast at h ⊢
      linear_combination h / 256) (fun v => ev_eq_zero rest_fluxX v)
    (fun v => ev_eq_zero rest_fluxY v) (fun v => ev_eq_zero rest_fluxZ v)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  simp only [zero_mul, add_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (by positivity)

end QED.FourLoop.SetFourA.Num.Reduction

end
