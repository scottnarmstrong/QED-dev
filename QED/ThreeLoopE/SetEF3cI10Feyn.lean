/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI10Def
public import QED.ThreeLoopE.SetEF3cI10Sector
import QED.ThreeLoopE.SetEF3cI10Analytic
import QED.DimReg.ThreeLoopVal8D8I9Change
import QED.ThreeLoopD.SetDMastersI9Analytic
import QED.DimReg.BetaPrimeNested

/-!
# Reduction of the I₁₀ Schwinger integral

The graph of `I₁₀` has two bubbles, each with a photon and a massive line, joined to the third
photon. Its first Symanzik polynomial is the one of `I₉`, so the coordinates of
`QED/DimReg/ThreeLoopVal8D8I9Change.lean` apply. The total scale gives `Γ(3ε - 1)`. In the bubble
share `y` the remaining factor is `y / ρ + (1 - y) / σ - (1 - w)`; the substitution `y = z ρ / τ`,
`τ = z ρ + (1 - z) σ`, turns `y / ρ + (1 - y) / σ` into `1 / τ` and gives `i10Feyn`.
-/

public section

open Complex MeasureTheory Set MvPolynomial QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.Sector
open QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The Symanzik polynomials of `I₁₀`, parameters on `D₆, D₂, D₈, D₄, D₇`. -/
@[expose]
noncomputable def f3cI10Family : FeynmanFamily 5 :=
  let a : MvPolynomial (Fin 5) ℝ := X 0
  let b := X 1
  let c := X 2
  let d := X 3
  let z := X 4
  ⟨3, (a + b) * (c + d) * z + a * b * (c + d) + c * d * (a + b),
    z * (b ^ 2 * (c + d) + d ^ 2 * (a + b)) + (b + d) * (a * b * (c + d) + c * d * (a + b))⟩

theorem f3cI10Family_homogeneous : f3cI10Family.IsHomogeneous := by
  let ha := isHomogeneous_X (σ := Fin 5) ℝ 0
  let hb := isHomogeneous_X (σ := Fin 5) ℝ 1
  let hc := isHomogeneous_X (σ := Fin 5) ℝ 2
  let hd := isHomogeneous_X (σ := Fin 5) ℝ 3
  let hz := isHomogeneous_X (σ := Fin 5) ℝ 4
  let hs := ((ha.mul hb).mul (hc.add hd)).add ((hc.mul hd).mul (ha.add hb))
  have hU := (((ha.add hb).mul (hc.add hd)).mul hz).add hs
  rw [← add_assoc] at hU
  exact ⟨hU, (hz.mul (((hb.pow 2).mul (hc.add hd)).add ((hd.pow 2).mul (ha.add hb)))).add
    ((hb.add hd).mul hs)⟩

/-- The first Symanzik polynomial. -/
@[expose]
def f3cI10U (x : Fin 5 → ℝ) : ℝ :=
  (x 0 + x 1) * (x 2 + x 3) * x 4 + x 0 * x 1 * (x 2 + x 3) + x 2 * x 3 * (x 0 + x 1)

/-- The second Symanzik polynomial at `p² = -1`. -/
@[expose]
def f3cI10F (x : Fin 5 → ℝ) : ℝ :=
  x 4 * (x 1 ^ 2 * (x 2 + x 3) + x 3 ^ 2 * (x 0 + x 1)) +
    (x 1 + x 3) * (x 0 * x 1 * (x 2 + x 3) + x 2 * x 3 * (x 0 + x 1))

theorem f3cI10Family_evalU (x : Fin 5 → ℝ) : eval x f3cI10Family.U = f3cI10U x := by
  simp only [f3cI10Family, f3cI10U, map_add, map_mul, eval_X]

theorem f3cI10Family_evalF (x : Fin 5 → ℝ) : eval x f3cI10Family.F = f3cI10F x := by
  simp only [f3cI10Family, f3cI10F, map_add, map_mul, map_pow, eval_X]

theorem f3cI10U_pos (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) : 0 < f3cI10U x := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  have h₄ := hx 4
  unfold f3cI10U
  positivity

theorem f3cI10F_pos (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) : 0 < f3cI10F x := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  have h₄ := hx 4
  unfold f3cI10F
  positivity

/-- The checked sector polynomial is `U + F`. -/
theorem f3cI10Poly_eval (x : Fin 5 → ℝ) : f3cI10U x + f3cI10F x = f3cI10Poly.eval x := by
  simp only [f3cI10Poly, NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI10U, f3cI10F]
  ring

theorem f3cI10Family_lpPoly : f3cI10Family.lpPoly = fun x => f3cI10Poly.eval x := by
  funext x
  rw [FeynmanFamily.lpPoly, map_add, f3cI10Family_evalU, f3cI10Family_evalF, f3cI10Poly_eval]

theorem f3cI10Family_projA (ε : ℂ) :
    f3cI10Family.projA (fun _ => 1) (d8UnitDim ε) = 3 * ε - 1 := by
  simp [FeynmanFamily.projA, f3cI10Family, d8UnitDim]
  ring

theorem f3cI10Family_projB (ε : ℂ) :
    f3cI10Family.projB (fun _ => 1) (d8UnitDim ε) = 3 - 4 * ε := by
  simp [FeynmanFamily.projB, f3cI10Family, d8UnitDim]
  ring

/-! ### The Schwinger integrand in the bubble coordinates -/

private def i10C (x : ℝ) : ℝ := x * (1 - x)

/-- `y / ρ + (1 - y) / σ - (1 - w)`. -/
private noncomputable def i10Q (x k y w : ℝ) : ℝ := y / x + (1 - y) / k - (1 - w)

private theorem i10Q_pos {x k y w : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) : 0 < i10Q x k y w := by
  have h₁ : y ≤ y / x := le_div_self hy.1.le hx.1 hx.2.le
  have h₂ : 1 - y ≤ (1 - y) / k := le_div_self (sub_pos.mpr hy.2).le hk.1 hk.2.le
  unfold i10Q
  linarith [hw.1]

private noncomputable def i10Ray (ε : ℂ) (x k y w r : ℝ) : ℂ :=
  ((i10C k : ℂ) ^ (-ε) * ((i10C x : ℂ) ^ (-ε) * (w : ℂ) ^ (2 * ε - 1) * i9WtY ε y)) *
    ((r : ℂ) ^ (3 * ε - 1 - 1) * exp (-((w * i10Q x k y w * r : ℝ) : ℂ)))

private theorem i10Pair_sum {u x : ℝ} (hx : x ∈ Ioo 0 1) :
    u / (1 - x) + u / x = u / i10C x := by
  unfold i10C
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem i10Pair_mul {u x : ℝ} (hx : x ∈ Ioo 0 1) :
    (u / (1 - x)) * (u / x) = u ^ 2 / i10C x := by
  unfold i10C
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']

private theorem i10_natPow {t : ℝ} (ht : 0 < t) (n : ℕ) (s : ℂ) :
    ((t ^ n : ℝ) : ℂ) ^ s = (t : ℂ) ^ ((n : ℂ) * s) := by
  simpa only [Real.rpow_natCast, ofReal_natCast] using
    (cpow_mul_ofReal_nonneg ht.le (n : ℝ) s).symm

private theorem i10_pow_shift {t : ℝ} (ht : 0 < t) (n : ℕ) (a b : ℂ)
    (h : (n : ℂ) + a = b) : (t : ℂ) ^ n * (t : ℂ) ^ a = (t : ℂ) ^ b := by
  rw [← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), h]

private theorem i10_cpow_pull (ε : ℂ) {c k y w r : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hy : 0 < y) (hy' : 0 < 1 - y) (hw : 0 < w) (hr : 0 < r) :
    ((r ^ 4 * w ^ 3 * y * (1 - y) / (c * k) ^ 2 : ℝ) : ℂ) *
      ((r ^ 3 * w ^ 2 * y * (1 - y) / (c * k) : ℝ) : ℂ) ^ (ε - 2) =
    (k : ℂ) ^ (-ε) * ((c : ℂ) ^ (-ε) * (w : ℂ) ^ (2 * ε - 1) * i9WtY ε y) *
      (r : ℂ) ^ (3 * ε - 1 - 1) := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hcp : (↑(c * k) : ℂ) ^ (-(ε - 2)) =
      (c : ℂ) ^ (2 - ε) * (k : ℂ) ^ (2 - ε) := by
    rw [cpow_ofReal_mul hc.le hk.le, show -(ε - 2) = 2 - ε by ring]
  rw [show r ^ 3 * w ^ 2 * y * (1 - y) / (c * k) =
    r ^ 3 * w ^ 2 * y * (1 - y) * (c * k)⁻¹ by rw [div_eq_mul_inv],
    ofReal_mul_inv_cpow (by positivity) (mul_pos hc hk), hcp,
    cpow_ofReal_mul (by positivity) hy'.le, cpow_ofReal_mul (by positivity) hy.le,
    cpow_ofReal_mul (by positivity) (by positivity), i10_natPow hr, i10_natPow hw]
  push_cast
  let R : ℂ := r
  let W : ℂ := w
  let Y : ℂ := y
  let V : ℂ := 1 - (y : ℂ)
  let C : ℂ := c
  let K : ℂ := k
  change R ^ 4 * W ^ 3 * Y * V / (C * K) ^ 2 *
    (((R ^ ((3 : ℂ) * (ε - 2)) * W ^ ((2 : ℂ) * (ε - 2))) *
      Y ^ (ε - 2) * V ^ (ε - 2)) * (C ^ (2 - ε) * K ^ (2 - ε))) =
    K ^ (-ε) * (C ^ (-ε) * W ^ (2 * ε - 1) * i9WtY ε y) * R ^ (3 * ε - 1 - 1)
  have hc'' : C ^ (2 - ε) / C ^ 2 = C ^ (-ε) := by
    rw [← cpow_natCast, ← cpow_sub _ _ hc']
    congr 1
    ring
  have hk'' : K ^ (2 - ε) / K ^ 2 = K ^ (-ε) := by
    rw [← cpow_natCast, ← cpow_sub _ _ hk']
    congr 1
    ring
  have hR := i10_pow_shift hr 4 (3 * (ε - 2)) (3 * ε - 1 - 1) (by push_cast; ring)
  have hW := i10_pow_shift hw 3 (2 * (ε - 2)) (2 * ε - 1) (by push_cast; ring)
  have hY := i10_pow_shift hy 1 (ε - 2) (ε - 1) (by push_cast; ring)
  have hV := i10_pow_shift hy' 1 (ε - 2) (ε - 1) (by push_cast; ring)
  simp only [pow_one, ofReal_sub, ofReal_one] at hY hV
  unfold i9WtY
  push_cast
  change _ = K ^ (-ε) * (C ^ (-ε) * W ^ (2 * ε - 1) *
    (Y ^ (ε - 1) * V ^ (ε - 1))) * R ^ (3 * ε - 1 - 1)
  rw [← hR, ← hW, ← hY, ← hV, ← hc'', ← hk'', mul_pow]
  ring

private theorem i10Ray_pull (ε : ℂ) {p : Fin 5 → ℝ} (hp : p ∈ d8I9Dom) :
    d8I9Jac p • f3cI10Family.schwIntegrand (fun _ => 1) (d8UnitDim ε) (d8I9Map p) =
      i10Ray ε (p 0) (p 1) (p 2) (p 3) (p 4) := by
  let x := p 0
  let k := p 1
  let y := p 2
  let w := p 3
  let r := p 4
  let c := i10C x
  let e := i10C k
  let u := r * w * y
  let v := r * w * (1 - y)
  let t := r * (1 - w)
  let q := d8I9Map p
  obtain ⟨hx, hk, hy, hw, hr⟩ := hp
  have hc : 0 < c := i9_c_pos hx
  have he : 0 < e := i9_c_pos hk
  have hx₀ : 0 < x := hx.1
  have hk₀ : 0 < k := hk.1
  have hy₀ : 0 < y := hy.1
  have hy₁ : 0 < 1 - y := sub_pos.mpr hy.2
  have hw₀ : 0 < w := hw.1
  have hr₀ : 0 < r := hr
  have ha : q 0 + q 1 = u / c := i10Pair_sum hx
  have hb : q 2 + q 3 = v / e := i10Pair_sum hk
  have hA : q 0 * q 1 = u ^ 2 / c := i10Pair_mul hx
  have hB : q 2 * q 3 = v ^ 2 / e := i10Pair_mul hk
  have h1 : q 1 = u / x := rfl
  have h3 : q 3 = v / k := rfl
  have ht : q 4 = t := rfl
  have hU : f3cI10U q = r ^ 3 * w ^ 2 * y * (1 - y) / (c * e) := by
    rw [f3cI10U, ha, hb, hA, hB, ht]
    field_simp [hc.ne', he.ne']
    dsimp [t, u, v]
    ring
  have hF' : f3cI10F q = (q 1 + q 3) * f3cI10U q -
      q 4 * (q 0 * q 1 * (q 2 + q 3) + q 2 * q 3 * (q 0 + q 1)) := by
    unfold f3cI10F f3cI10U
    ring
  have hF : f3cI10F q / f3cI10U q = w * i10Q x k y w * r := by
    rw [hF', hU, ha, hb, hA, hB, h1, h3, ht]
    unfold i10Q
    field_simp [hc.ne', he.ne', hr₀.ne', hw₀.ne', hy₀.ne', hy₁.ne', hx₀.ne', hk₀.ne']
    dsimp [u, v, t]
    ring
  unfold FeynmanFamily.schwIntegrand
  simp only [sub_self, cpow_zero, Finset.prod_const_one, one_mul, f3cI10Family_evalU,
    f3cI10Family_evalF]
  change d8I9Jac p • ((f3cI10U q : ℂ) ^ (-(d8UnitDim ε / 2)) *
    exp (-((f3cI10F q / f3cI10U q : ℝ) : ℂ))) = _
  rw [hF, hU, show -(d8UnitDim ε / 2) = ε - 2 by unfold d8UnitDim; ring, Complex.real_smul]
  unfold i10Ray
  change _ = _ * (_ * exp (-((w * i10Q x k y w * r : ℝ) : ℂ)))
  rw [← mul_assoc, ← mul_assoc]
  change (((r ^ 4 * w ^ 3 * y * (1 - y) / (c * e) ^ 2 : ℝ) : ℂ) * _) * _ = _
  rw [i10_cpow_pull ε hc he hy₀ hy₁ hw₀ hr₀]

/-- The density after the integration over the scale. -/
private noncomputable def i10Pre (ε : ℂ) (x k w y : ℝ) : ℂ :=
  (i10C k : ℂ) ^ (-ε) * (i10C x : ℂ) ^ (-ε) * (w : ℂ) ^ (-ε) * i9WtY ε y *
    (i10Q x k y w : ℂ) ^ (1 - 3 * ε)

private theorem i10Ray_integral {ε : ℂ} (ha : 1 / 3 < ε.re) {x k y w : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    (∫ r in Ioi (0 : ℝ), i10Ray ε x k y w r) = Gamma (3 * ε - 1) * i10Pre ε x k w y := by
  have hQ := i10Q_pos hx hk hy hw
  have hA : 0 < (3 * ε - 1).re := by norm_num [sub_re, mul_re]; linarith
  unfold i10Ray
  rw [integral_const_mul, SchwingerProj.integral_ray hA (mul_pos hw.1 hQ),
    cpow_ofReal_mul hw.1.le hQ.le, show -(3 * ε - 1) = 1 - 3 * ε by ring]
  unfold i10Pre
  have h : (w : ℂ) ^ (2 * ε - 1) * (w : ℂ) ^ (1 - 3 * ε) = (w : ℂ) ^ (-ε) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hw.1.ne')]
    congr 1
    ring
  rw [← h]
  ring

/-! ### The substitution in the bubble share -/

private noncomputable def i10Y (x k z : ℝ) : ℝ := z * x / i10Tau z x k

private theorem i10Y_deriv {x k z : ℝ} (h : 0 < i10Tau z x k) :
    HasDerivAt (i10Y x k) (x * k / i10Tau z x k ^ 2) z := by
  have h₁ : HasDerivAt (fun z : ℝ => z * x) x z := by simpa using (hasDerivAt_id z).mul_const x
  have h₂ : HasDerivAt (fun z : ℝ => i10Tau z x k) (x - k) z := by
    exact (h₁.add (((hasDerivAt_id z).const_sub 1).mul_const k)).congr_deriv (by ring)
  convert h₁.div h₂ h.ne' using 1
  congr 1
  unfold i10Tau
  ring

private theorem i10Y_sub {x k z : ℝ} (h : 0 < i10Tau z x k) :
    1 - i10Y x k z = (1 - z) * k / i10Tau z x k := by
  unfold i10Y
  rw [eq_div_iff h.ne', sub_mul, div_mul_cancel₀ _ h.ne']
  unfold i10Tau
  ring

private theorem i10Y_image {x k : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    i10Y x k '' Ioo 0 1 = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hτ := (i10Tau_mem hz hx hk).1
    refine ⟨div_pos (mul_pos hz.1 hx.1) hτ, sub_pos.mp ?_⟩
    rw [i10Y_sub hτ]
    exact div_pos (mul_pos (sub_pos.mpr hz.2) hk.1) hτ
  · intro hy
    have h₁ := mul_pos hy.1 hk.1
    have h₂ := mul_pos (sub_pos.mpr hy.2) hx.1
    have hs := add_pos h₁ h₂
    have hx₀ := hx.1
    have hk₀ := hk.1
    refine ⟨y * k / (y * k + (1 - y) * x), ⟨div_pos h₁ hs, (div_lt_one hs).mpr (by linarith)⟩, ?_⟩
    have hτ : i10Tau (y * k / (y * k + (1 - y) * x)) x k = x * k / (y * k + (1 - y) * x) := by
      unfold i10Tau
      field_simp [hs.ne']
      ring
    unfold i10Y
    rw [hτ]
    field_simp [hs.ne', hx₀.ne', hk₀.ne']

private theorem i10Y_inj {x k : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    InjOn (i10Y x k) (Ioo 0 1) := by
  intro z hz z' hz' h
  have h₁ := (i10Tau_mem hz hx hk).1
  have h₂ := (i10Tau_mem hz' hx hk).1
  unfold i10Y at h
  rw [div_eq_div_iff h₁.ne' h₂.ne'] at h
  have H : x * k * (z - z') = 0 := by
    unfold i10Tau at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (mul_pos hx.1 hk.1).ne')

private theorem i10Y_pull (ε : ℂ) {x k w z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    |x * k / i10Tau z x k ^ 2| • i10Pre ε x k w (i10Y x k z) = i10FeynF ε (z, x, k, w) := by
  let t := i10Tau z x k
  have ht : t ∈ Ioo (0 : ℝ) 1 := i10Tau_mem hz hx hk
  have ht₀ : 0 < t := ht.1
  have hx₀ := hx.1
  have hk₀ := hk.1
  have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
  have hk₁ : 0 < 1 - k := sub_pos.mpr hk.2
  have hz₀ := hz.1
  have hz₁ : 0 < 1 - z := sub_pos.mpr hz.2
  have hP : 0 < 1 - (1 - w) * t := by nlinarith [ht.1, ht.2, hw.1, hw.2]
  have hQ : i10Q x k (i10Y x k z) w = (1 - (1 - w) * t) * t⁻¹ := by
    unfold i10Q
    rw [i10Y_sub ht₀]
    unfold i10Y
    change z * x / t / x + (1 - z) * k / t / k - (1 - w) = _
    field_simp
    ring
  rw [abs_of_pos (by positivity), Complex.real_smul]
  unfold i10Pre i9WtY i10FeynF i10A i10W i10C
  rw [hQ, i10Y_sub ht₀]
  unfold i10Y
  change ((x * k / t ^ 2 : ℝ) : ℂ) * (((k * (1 - k) : ℝ) : ℂ) ^ (-ε) *
    ((x * (1 - x) : ℝ) : ℂ) ^ (-ε) * (w : ℂ) ^ (-ε) *
      (((z * x * t⁻¹ : ℝ) : ℂ) ^ (ε - 1) * (((1 - z) * k * t⁻¹ : ℝ) : ℂ) ^ (ε - 1)) *
        (((1 - (1 - w) * t) * t⁻¹ : ℝ) : ℂ) ^ (1 - 3 * ε)) =
    ((1 - x : ℝ) : ℂ) ^ (-ε) * ((1 - k : ℝ) : ℂ) ^ (-ε) * ((z * (1 - z) : ℝ) : ℂ) ^ (ε - 1) *
      (t : ℂ) ^ (ε - 1) * (w : ℂ) ^ (-ε) * ((1 - (1 - w) * t : ℝ) : ℂ) ^ (1 - 3 * ε)
  rw [ofReal_mul_inv_cpow (by positivity) ht₀, ofReal_mul_inv_cpow (by positivity) ht₀,
    ofReal_mul_inv_cpow hP.le ht₀, cpow_ofReal_mul hk₀.le hk₁.le, cpow_ofReal_mul hx₀.le hx₁.le,
    cpow_ofReal_mul hz₀.le hx₀.le, cpow_ofReal_mul hz₁.le hk₀.le, cpow_ofReal_mul hz₀.le hz₁.le]
  have sh {s : ℝ} (hs : 0 < s) : (s : ℂ) * (s : ℂ) ^ (-ε) * (s : ℂ) ^ (ε - 1) = 1 := by
    have h := ofReal_ne_zero.mpr hs.ne'
    nth_rw 1 [← cpow_one (s : ℂ)]
    rw [← cpow_add _ _ h, ← cpow_add _ _ h, show 1 + -ε + (ε - 1) = 0 by ring, cpow_zero]
  have hT : ((t : ℂ) ^ 2)⁻¹ * ((t : ℂ) ^ (-(ε - 1)) * (t : ℂ) ^ (-(ε - 1)) *
      (t : ℂ) ^ (-(1 - 3 * ε))) = (t : ℂ) ^ (ε - 1) := by
    have h := ofReal_ne_zero.mpr ht₀.ne'
    rw [← cpow_natCast, ← cpow_neg, ← cpow_add _ _ h, ← cpow_add _ _ h, ← cpow_add _ _ h]
    congr 1
    push_cast
    ring
  rw [← hT, ofReal_div, ofReal_mul, ofReal_pow, div_eq_mul_inv]
  linear_combination (((t : ℂ) ^ 2)⁻¹ * ((1 - x : ℝ) : ℂ) ^ (-ε) * ((1 - k : ℝ) : ℂ) ^ (-ε) *
    (w : ℂ) ^ (-ε) * (z : ℂ) ^ (ε - 1) * ((1 - z : ℝ) : ℂ) ^ (ε - 1) *
    (t : ℂ) ^ (-(ε - 1)) * (t : ℂ) ^ (-(ε - 1)) * (t : ℂ) ^ (-(1 - 3 * ε)) *
    ((1 - (1 - w) * t : ℝ) : ℂ) ^ (1 - 3 * ε)) *
      (((k : ℂ) * (k : ℂ) ^ (-ε) * (k : ℂ) ^ (ε - 1)) * sh hx₀ + sh hk₀)

private theorem i10Y_integral (ε : ℂ) {x k w : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    (∫ y in Ioo (0 : ℝ) 1, i10Pre ε x k w y) = ∫ z in Ioo (0 : ℝ) 1, i10FeynF ε (z, x, k, w) := by
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun z hz => (i10Y_deriv (i10Tau_mem hz hx hk).1).hasDerivWithinAt) (i10Y_inj hx hk)
    (i10Pre ε x k w)
  rw [i10Y_image hx hk] at H
  exact H.trans (setIntegral_congr_fun measurableSet_Ioo fun z hz => i10Y_pull ε hx hk hw hz)

/-! ### The reduction -/

private noncomputable def i10Fractions : (Fin 4 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (2 : Fin 4)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin 3)).trans
        ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)))

private theorem i10Fractions_preserving : MeasurePreserving i10Fractions volume volume := by
  exact ((MeasurePreserving.id volume).prod
      (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin 3)))).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (2 : Fin 4))

/-- **The absolutely convergent Schwinger integral of I₁₀** is `Γ(3ε - 1)` times the
Feynman-parameter integral. -/
theorem f3cI10_schwinger_eq_i10Feyn {ε : ℂ} (ha : 1 / 3 < ε.re) (hb : ε.re < 1 / 2)
    (hI : IntegrableOn (f3cI10Family.schwIntegrand (fun _ => 1) (d8UnitDim ε)) (posOrthant 5)) :
    (∫ q in posOrthant 5, f3cI10Family.schwIntegrand (fun _ => 1) (d8UnitDim ε) q) =
      Gamma (3 * ε - 1) * i10Feyn ε := by
  let f := f3cI10Family.schwIntegrand (fun _ => 1) (d8UnitDim ε)
  let e := (LPChange.splitLast 4).trans ((MeasurableEquiv.refl ℝ).prodCongr i10Fractions)
  let g (z : ℝ × (ℝ × (ℝ × ℝ × ℝ))) := i10Ray ε z.2.2.1 z.2.2.2.1 z.2.1 z.2.2.2.2 z.1
  let J : Set ℝ := Ioo 0 1
  have hm : MeasurePreserving e volume volume :=
    ((MeasurePreserving.id volume).prod i10Fractions_preserving).comp
      (LPChange.measurePreserving_splitLast (m := 4))
  have hmp : e ⁻¹' (Ioi (0 : ℝ) ×ˢ i10FeynCube) = d8I9Dom := by
    ext z
    change (0 < z 4 ∧ z 2 ∈ Ioo 0 1 ∧ z 0 ∈ Ioo 0 1 ∧ z 1 ∈ Ioo 0 1 ∧ z 3 ∈ Ioo 0 1) ↔ _
    simp only [d8I9Dom, mem_ofPred_eq]
    tauto
  have he (z : Fin 5 → ℝ) (hz : z ∈ d8I9Dom) :
      d8I9Jac z • f (d8I9Map z) = g (e z) := i10Ray_pull ε hz
  have hI' := ((d8_i9_change f).1.mp hI).congr_fun he measurableSet_d8I9Dom
  change IntegrableOn (g ∘ e) d8I9Dom at hI'
  rw [← hmp, hm.integrableOn_comp_preimage e.measurableEmbedding] at hI'
  change (∫ z in posOrthant 5, f z) = _
  rw [(d8_i9_change f).2, setIntegral_congr_fun measurableSet_d8I9Dom he,
    ← hmp, hm.setIntegral_preimage_emb e.measurableEmbedding g]
  unfold IntegrableOn at hI'
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hI' ⊢
  let G (z : ℝ × (ℝ × ℝ × ℝ)) := Gamma (3 * ε - 1) * i10Pre ε z.2.1 z.2.2.1 z.2.2.2 z.1
  have hr : ∀ z ∈ i10FeynCube, (∫ r in Ioi (0 : ℝ), g (r, z)) = G z := fun z hz =>
    i10Ray_integral ha hz.2.1 hz.2.2.1 hz.1 hz.2.2.2
  have hG : IntegrableOn G i10FeynCube :=
    IntegrableOn.congr_fun hI'.integral_prod_right hr measurableSet_i10FeynCube
  have hF := integrableOn_i10FeynF (by linarith : 0 < ε.re) hb
  rw [integral_prod_symm _ hI', setIntegral_congr_fun measurableSet_i10FeynCube hr, i10Feyn_eq]
  unfold IntegrableOn at hG hF
  have hS : (volume.restrict i10FeynCube : Measure (ℝ × ℝ × ℝ × ℝ)) =
      (volume.restrict J).prod (volume.restrict (J ×ˢ (J ×ˢ J))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hS] at hG hF ⊢
  rw [integral_prod_symm _ hG, integral_prod_symm _ hF, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    fun p hp => ?_
  change (∫ y in J, Gamma (3 * ε - 1) * i10Pre ε p.1 p.2.1 p.2.2 y) =
    Gamma (3 * ε - 1) * ∫ z in J, i10FeynF ε (z, p.1, p.2.1, p.2.2)
  rw [integral_const_mul, i10Y_integral ε hp.1 hp.2.1 hp.2.2]

end QED.ThreeLoopE
