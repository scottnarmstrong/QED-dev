/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.UnitBoundAtom

/-!
# The self-energy class of the two-loop density at a point

At a point `(x, σ)` the integrand of the self-energy class is `x⁻¹ ksDYA 1 u x s σ`. Its derivative
in `s` is `leadA x σ s / u + remA x σ s u` (`hasDerivAt_nodeA`), and `remA` is bounded by a multiple
of `(1 - x) ^ (-3/4) u ^ (-3/2)`, uniformly in `s ≥ 0` (`tail_remA`).
-/

@[expose] public section

open Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.UnitBound

noncomputable section

/-- `σ (1 - σ)`. -/
def hump (σ : ℝ) : ℝ := σ * (1 - σ)

/-- The one-loop denominator `1 + σ (1 - σ) s`. -/
def loopA (σ s : ℝ) : ℝ := 1 + hump σ * s

theorem ksDA_loopA (s σ : ℝ) : ksDA 1 s σ = loopA σ s := by
  unfold ksDA loopA hump; ring

theorem hump_mem {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) : 0 < hump σ ∧ hump σ ≤ 1 := by
  obtain ⟨h0, h1⟩ := hσ
  have : 0 < 1 - σ := by linarith
  exact ⟨mul_pos h0 this, by unfold hump; nlinarith⟩

theorem loopA_ge {σ s : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) : 1 ≤ loopA σ s := by
  have := mul_nonneg (hump_mem hσ).1.le hs
  unfold loopA
  linarith

theorem continuous_loopA (σ : ℝ) : Continuous (loopA σ) := by unfold loopA; fun_prop

theorem hasDerivAt_loopA (σ s : ℝ) : HasDerivAt (loopA σ) (hump σ) s := by
  unfold loopA
  simpa using ((hasDerivAt_id' s).const_mul (hump σ)).const_add 1

/-- The coefficient of the quadratic denominator, divided by the denominator. -/
def coefA (x σ s : ℝ) : ℝ :=
  16 * hump σ * (3 + x) / loopA σ s + 16 * (1 - x) * σ ^ 2 * (1 - 1 / loopA σ s)

/-- The coefficient of the linear denominator. -/
def coefA' (x σ : ℝ) : ℝ := 16 * (1 - x) * σ * (5 * σ - 3)

/-- The coefficient of `1/u` in the derivative in `s` of the self-energy class. -/
def leadA (x σ s : ℝ) : ℝ := hump σ * (1 - σ) * (coefA' x σ - coefA x σ s) / loopA σ s

/-- The derivative in `s` of the self-energy class without its `1/u` term. -/
def remA (x σ s u : ℝ) : ℝ :=
  -leadA x σ s * (x ^ 2 / (u * denQ x (fun _ => 1) s u)) +
    -(hump σ * coefA' x σ * (1 - x)) *
      (x * (1 - x) * denL x (1 - σ) (fun _ => 1) (loopA σ) s u / denQ x (fun _ => 1) s u ^ 2) +
    hump σ * coefA x σ s * (1 - x) *
      ((1 - σ) / (denQ x (fun _ => 1) s u * denS x (1 - σ) (fun _ => 1) (loopA σ) s u))

variable {x σ : ℝ}

theorem nodeA (hx : x ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    Node x (1 - σ) (fun _ => 1) (loopA σ) where
  mem := hx
  pos := by linarith [hσ.2]
  le := by linarith [hσ.1]
  cont := continuousOn_const
  cont' := (continuous_loopA σ).continuousOn
  one _ _ := le_rfl
  one' _ hs := loopA_ge hσ hs

/-- The derivative of the elementary function `ksDLin` along a path of its parameters. -/
theorem hasDerivAt_lin {A a₀ : ℝ → ℝ} {A' a₀' b Y s : ℝ} (a₁ : ℝ) (dA : HasDerivAt A A' s)
    (da : HasDerivAt a₀ a₀' s) (hA : 0 < A s) (hb : 0 < b) (hY : 0 < Y) :
    HasDerivAt (fun s => ksDLin (A s) b Y (a₀ s) a₁)
      (a₀' * (Y / (b * A s) - Real.log ((A s + b * Y) / A s) / b ^ 2) -
        A' * (a₀ s * Y ^ 2 / (A s ^ 2 * (A s + b * Y))) +
        2 * a₁ * A' * (Real.log ((A s + b * Y) / A s) / b ^ 2 - Y / (b * A s))) s := by
  have hS : 0 < A s + b * Y := by positivity
  have dS := dA.add_const (b * Y)
  have dL := (dS.fun_div dA hA.ne').log (div_pos hS hA).ne'
  have h := (da.fun_mul (((hasDerivAt_const s Y).fun_div (dA.const_mul b)
    (mul_pos hb hA).ne').fun_sub (dL.div_const (b ^ 2)))).fun_add
      ((((dS.fun_mul dL).sub_const (b * Y)).div_const (b ^ 2)).const_mul (2 * a₁))
  refine h.congr_deriv ?_
  generalize Real.log ((A s + b * Y) / A s) = L
  field_simp
  ring

/-- The algebra behind `hasDerivAt_nodeA`. -/
theorem nodeA_algebra {x p q u k A Y c d a₁ L S : ℝ} (hx : x ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hu : u ≠ 0) (hA : A ≠ 0) (hS : S ≠ 0) (hY : Y ≠ 0) (e : q = x ^ 2 + p * u)
    (eS : S = A + q / (x * p) * Y) :
    x⁻¹ * ((c + 2 * a₁) * k * (Y / (q / (x * p) * A) - L / (q / (x * p)) ^ 2) -
        k * (d * A * Y ^ 2 / (A ^ 2 * S)) +
        2 * a₁ * k * (L / (q / (x * p)) ^ 2 - Y / (q / (x * p) * A))) =
      k * Y * (c - d) / A / u + (-(k * Y * (c - d) / A) * (x ^ 2 / (u * q)) +
        -(k * c * p) * (x * p * L / q ^ 2) + k * d * p * (Y / (q * S))) := by
  have e1 : Y / (A * S) = x * p / q * (1 / A - 1 / S) := by
    have h : 1 / A - 1 / S = q / (x * p) * Y / (A * S) := by
      rw [div_sub_div _ _ hA hS]
      congr 1
      rw [eS]
      ring
    rw [h]
    field_simp
  have e2 : 1 / u - x ^ 2 / (u * q) = p / q := by
    field_simp
    linarith
  have e3 : x⁻¹ * (k * (d * A * Y ^ 2 / (A ^ 2 * S))) = x⁻¹ * k * d * Y * (Y / (A * S)) := by
    field_simp
  calc _ = k * c * (Y * p / (q * A) - x * p ^ 2 * L / q ^ 2) -
        x⁻¹ * (k * (d * A * Y ^ 2 / (A ^ 2 * S))) := by
        field_simp
        ring
    _ = k * Y * (c - d) / A * (p / q) - k * c * p * (x * p * L / q ^ 2) +
        k * d * p * (Y / (q * S)) := by
        rw [e3, e1]
        field_simp
        ring
    _ = _ := by rw [← e2]; ring

/-- **The derivative of the self-energy class at a point.** -/
theorem hasDerivAt_nodeA (hx : x ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 < u) :
    HasDerivAt (fun s => x⁻¹ * ksDYA 1 u x s σ) (leadA x σ s / u + remA x σ s u) s := by
  have n := nodeA hx hσ
  have hA : 0 < loopA σ s := zero_lt_one.trans_le (loopA_ge hσ hs)
  have hq := n.q_pos hs hu
  have hS := n.S_pos hs hu
  have hR := n.R_pos hs hu
  have hx0 := hx.1.ne'
  have hp := n.p_pos.ne'
  have hb : ksDb 1 u x = denR x (fun _ => 1) s u := by
    unfold ksDb denR denQ
    field_simp
    ring
  have hL : Real.log ((loopA σ s + denR x (fun _ => 1) s u * (1 - σ)) / loopA σ s) =
      denL x (1 - σ) (fun _ => 1) (loopA σ) s u := by
    rw [denL]
    congr 1
    field_simp
  have da : HasDerivAt (fun s => ksDa0 1 x s σ) (16 * hump σ * ((1 - x) * σ ^ 2)) s := by
    have := (((hasDerivAt_id' s).const_mul ((1 - x) * σ ^ 2)).const_add
      (4 * 1 ^ 2 - (1 - x) * 1 ^ 2)).const_mul (16 * σ * (1 - σ))
    refine this.congr_deriv ?_
    unfold hump
    ring
  have h := (hasDerivAt_lin (ksDa1 x σ) (hasDerivAt_loopA σ s) da hA hR n.pos).const_mul x⁻¹
  have e : (fun s => x⁻¹ * ksDYA 1 u x s σ) = fun s => x⁻¹ * ksDLin (loopA σ s)
      (denR x (fun _ => 1) s u) (1 - σ) (ksDa0 1 x s σ) (ksDa1 x σ) := by
    funext t
    rw [ksDYA, ksDA_loopA, hb]
    rfl
  rw [e]
  refine h.congr_deriv ?_
  have ha0 : ksDa0 1 x s σ = coefA x σ s * loopA σ s := by
    unfold coefA
    field_simp
    unfold ksDa0 loopA hump
    ring
  rw [hL, ha0]
  have := nodeA_algebra (x := x) (p := 1 - x) (q := denQ x (fun _ => 1) s u) (u := u)
    (k := hump σ) (A := loopA σ s) (Y := 1 - σ) (c := coefA' x σ) (d := coefA x σ s)
    (a₁ := ksDa1 x σ) (L := denL x (1 - σ) (fun _ => 1) (loopA σ) s u)
    (S := denS x (1 - σ) (fun _ => 1) (loopA σ) s u) hx0 hp hq.ne' hu.ne' hA.ne' hS.ne'
    n.pos.ne' (by unfold denQ; ring) rfl
  rw [show 16 * hump σ * ((1 - x) * σ ^ 2) = (coefA' x σ + 2 * ksDa1 x σ) * hump σ by
    unfold coefA' ksDa1; ring]
  exact this

/-! ### The bound -/

theorem inv_loopA_mem {s : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) :
    0 < 1 / loopA σ s ∧ 1 / loopA σ s ≤ 1 := by
  have h := loopA_ge hσ hs
  exact ⟨by positivity, (div_le_one (by linarith)).2 h⟩

theorem coefA_bound {s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) :
    |coefA x σ s| ≤ 80 := by
  obtain ⟨i0, i1⟩ := inv_loopA_mem hσ hs
  obtain ⟨k0, k1⟩ := hump_mem hσ
  obtain ⟨x0, x1⟩ := hx
  have hp : 0 < 1 - x := by linarith
  have hs2 : σ ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
  rw [coefA, ← mul_one_div]
  set i := 1 / loopA σ s
  have h1 : hump σ * (3 + x) * i ≤ 1 * 4 * 1 := by gcongr; linarith
  have h2 : (1 - x) * σ ^ 2 * (1 - i) ≤ 1 * 1 * 1 := by gcongr <;> linarith
  have h3 : 0 ≤ (1 - x) * σ ^ 2 * (1 - i) :=
    mul_nonneg (mul_nonneg hp.le (sq_nonneg σ)) (by linarith)
  have h4 : 0 ≤ hump σ * (3 + x) * i := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem coefA'_bound (hx : x ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) : |coefA' x σ| ≤ 48 := by
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨s0, s1⟩ := hσ
  have hp : 0 ≤ (1 - x) * σ := mul_nonneg (by linarith) s0.le
  have hp1 : (1 - x) * σ ≤ 1 := by nlinarith
  have e : coefA' x σ = 16 * (((1 - x) * σ) * (5 * σ - 3)) := by unfold coefA'; ring
  have h : |5 * σ - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  rw [e, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  nlinarith [abs_nonneg (5 * σ - 3)]

theorem leadA_bound {s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) :
    |leadA x σ s| ≤ 128 := by
  obtain ⟨i0, i1⟩ := inv_loopA_mem hσ hs
  obtain ⟨k0, k1⟩ := hump_mem hσ
  have h1 := coefA_bound hx hσ hs
  have h2 := coefA'_bound hx hσ
  have h3 := abs_sub (coefA' x σ) (coefA x σ s)
  have hY : 0 ≤ 1 - σ := by linarith [hσ.2]
  have hY1 : 1 - σ ≤ 1 := by linarith [hσ.1]
  have e : leadA x σ s = hump σ * (1 - σ) * (1 / loopA σ s) * (coefA' x σ - coefA x σ s) := by
    unfold leadA; ring
  have hf : hump σ * (1 - σ) * (1 / loopA σ s) ≤ 1 * 1 * 1 := by gcongr
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 1 * 1 * 1 * |coefA' x σ - coefA x σ s| := by gcongr
    _ ≤ _ := by linarith

theorem continuousOn_coefA (hσ : σ ∈ Ioo (0 : ℝ) 1) : ContinuousOn (coefA x σ) (Ici 0) := by
  have h0 : ∀ s ∈ Ici (0 : ℝ), loopA σ s ≠ 0 := fun s hs =>
    (zero_lt_one.trans_le (loopA_ge hσ hs)).ne'
  have hc := (continuous_loopA σ).continuousOn (s := Ici 0)
  exact (continuousOn_const.div hc h0).add
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div hc h0)))

theorem continuousOn_leadA (hσ : σ ∈ Ioo (0 : ℝ) 1) : ContinuousOn (leadA x σ) (Ici 0) :=
  (continuousOn_const.mul (continuousOn_const.sub (continuousOn_coefA hσ))).div
    (continuous_loopA σ).continuousOn fun _ hs => (zero_lt_one.trans_le (loopA_ge hσ hs)).ne'

/-- **The remainder of the self-energy class at a point**, uniformly in `s ≥ 0`. -/
theorem tail_remA (hx : x ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    Tail (400 * edge x) (remA x σ) := by
  have n := nodeA hx hσ
  obtain ⟨k0, k1⟩ := hump_mem hσ
  have p0 := n.p_pos
  have p1 : 1 - x ≤ 1 := by linarith [hx.1]
  have h1 := n.atom₄.coef (c := fun s => -leadA x σ s) (continuousOn_leadA hσ).neg
    fun s hs => by rw [abs_neg]; exact leadA_bound hx hσ hs
  have h2 := n.atom₂.coef (c := fun _ => -(hump σ * coefA' x σ * (1 - x))) (K := 48)
    continuousOn_const fun s hs => by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos k0, abs_of_pos p0]
      have h := coefA'_bound hx hσ
      have h' : hump σ * |coefA' x σ| * (1 - x) ≤ 1 * 48 * 1 := by gcongr
      linarith
  have h3 := n.atom₃.coef (c := fun s => hump σ * coefA x σ s * (1 - x)) (K := 80)
    ((continuousOn_const.mul (continuousOn_coefA hσ)).mul continuousOn_const) fun s hs => by
      rw [abs_mul, abs_mul, abs_of_pos k0, abs_of_pos p0]
      have h := coefA_bound hx hσ hs
      have h' : hump σ * |coefA x σ s| * (1 - x) ≤ 1 * 80 * 1 := by gcongr
      linarith
  have h := (h1.add h2).add h3
  rw [show 128 * edge x + 48 * (4 * edge x) + 80 * edge x = 400 * edge x by ring] at h
  exact h

end

end QED.FourLoop.DressedLoop.UnitBound

end
