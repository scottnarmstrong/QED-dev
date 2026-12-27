/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkRot

/-!
# The full rotation of three loop energies

The loop energies are moved along `tl c β z τ v`: at the spatial momenta `v s` the energies are
`z τ s + c s + β · v s`, where the factor `z` runs from `1` to `I` in the first quadrant, and `c`
and `β` are real. If on every line the real part of the energy stays below the energy of the mass
shell (`Low`), then no denominator vanishes on the way, also at a positive prescription `ε`, and at
`z = I` the absolute values of the denominators are bounded below uniformly in `0 ≤ ε ≤ 1`.

`Tilt R a e G` collects what is needed from an integrand `G ω`, where `ω` is a parameter for the
prescription and the external momenta. The class is closed under sums and products.
`Tilt.integrable`, `Tilt.integral_eq` and `Tilt.continuous_integral` say that the energy-first
integral at a positive prescription is an absolutely convergent integral over the rotated momenta,
and that this integral is continuous in `ω`, also where the prescription is zero.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.GradedProof.X0
open QED.Integration.ThreeLoop QED.TwoLoop.JointIntegralInvariance
open QED.TwoLoop (jointEnergyFirstIntegrable jointEnergyFirstIntegral)

/-! ### The path of the energies -/

/-- The real shift of the energies at the spatial momenta `v`. -/
def lift (c β : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (s : Fin 3) : ℝ := c s + ∑ i, β i * v s i

/-- The loop momenta with the energies `z τ s + c s + β · v s`. -/
def tl (c β : Fin 3 → ℝ) (z : ℂ) (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) : CLoops :=
  fun s => mk (z * τ s + (lift c β v s : ℝ)) (v s)

/-- The part of the real energy of a line that does not depend on its spatial momentum. -/
def height (c β : Fin 3 → ℝ) (r : Fin 3 → ℤ) (q : Fin 4 → ℝ) : ℝ :=
  q 0 - ∑ i, β i * q i.succ + ∑ s, (r s : ℝ) * c s

/-- The spatial momentum of a line. -/
def spat (r : Fin 3 → ℤ) (q : Fin 4 → ℝ) (v : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ s, (r s : ℝ) • v s + Fin.tail q

theorem lc_tl (c β : Fin 3 → ℝ) (r : Fin 3 → ℤ) (q : Fin 4 → ℝ) (z : ℂ) (τ : Fin 3 → ℝ)
    (v : Fin 3 → Fin 3 → ℝ) :
    lc r q (tl c β z τ v) = mk (z * ((linF r τ : ℝ) : ℂ) +
      ((∑ i, β i * spat r q v i + height c β r q : ℝ) : ℂ)) (spat r q v) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [lc, tl, Pi.add_apply, Pi.smul_apply, mk_zero, cv, smul_eq_mul, linF_real, lift,
      height, spat, Fin.tail, Fin.sum_univ_three]
    push_cast
    ring
  · simp [lc, tl, QED.ChainProof.RepsIntBB.mk, cv, spat, Finset.sum_apply, Fin.tail]

theorem tl_one (c β : Fin 3 → ℝ) (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    tl c β 1 τ v = fun s => cv (joinMomenta (τ + lift c β v) v s) := by
  funext s
  simp only [joinMomenta]
  rw [cv_cons, tl, one_mul]
  simp

theorem tl_smul (c β : Fin 3 → ℝ) (z : ℂ) (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (r : ℝ) :
    tl c β z (r • τ) v = tl c β (r * z) τ v := by
  funext s
  simp only [tl, Pi.smul_apply, smul_eq_mul, ofReal_mul]
  ring_nf

theorem continuous_mk : Continuous fun x : ℂ × (Fin 3 → ℝ) => mk x.1 x.2 := by
  refine continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ
  · exact continuous_fst
  · simp only [QED.ChainProof.RepsIntBB.mk, Fin.cons_succ]
    fun_prop

theorem continuous_tl : Continuous fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℂ × (Fin 3 → ℝ) ×
    (Fin 3 → Fin 3 → ℝ) => tl x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  refine continuous_pi fun s => ?_
  refine continuous_mk.comp (Continuous.prodMk ?_ (by fun_prop))
  unfold lift
  fun_prop

theorem differentiableAt_tl (c β : Fin 3 → ℝ) (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => tl c β w τ v) z := by
  refine differentiableAt_pi.2 fun s => ?_
  change DifferentiableAt ℂ (fun w : ℂ => (Fin.cons (w * (τ s : ℂ) + (lift c β v s : ℝ))
    (fun i => ((v s i : ℝ) : ℂ)) : Fin 4 → ℂ)) z
  exact differentiableAt_cons ((differentiableAt_id.mul_const _).add_const _)
    (differentiableAt_const _)

/-! ### Denominators on the path -/

/-- The part `1/2 ≤ |z| ≤ h` of the closed first quadrant. -/
def quarter (h : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ h}

/-- A line with the mass `M`: the real part `β · κ + w` of its energy stays below the energy of the
mass shell at every spatial momentum `κ`, with the margin `η`. -/
structure Low (β : Fin 3 → ℝ) (w M η : ℝ) : Prop where intro ::
  pos : 0 < η
  le_one : η ≤ 1
  le : ∀ κ : Fin 3 → ℝ, (∑ i, β i * κ i + w) ^ 2 + η * (1 + sq3 κ) ≤ sq3 κ + M ^ 2

theorem denC_mk (M ε : ℝ) (X : ℂ) (κ : Fin 3 → ℝ) :
    denC M ε (mk X κ) = -X ^ 2 + (sq3 κ + M ^ 2 : ℝ) - (ε : ℂ) * I := by
  rw [denC, dotC_mk]
  push_cast
  ring

/-- The square of a momentum on the path has a nonpositive imaginary part, or the real part that it
has at `x = 0`, or more. -/
theorem square_cases {z : ℂ} (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) (x o : ℝ) :
    (-(z * x + (o : ℂ)) ^ 2).im ≤ 0 ∨ -o ^ 2 ≤ (-(z * x + (o : ℂ)) ^ 2).re := by
  have e1 : (-(z * x + (o : ℂ)) ^ 2).im = -(2 * z.im * (x * (z.re * x + o))) := by
    simp [pow_two]
    ring
  have e2 : (-(z * x + (o : ℂ)) ^ 2).re = (z.im * x) ^ 2 - (z.re * x + o) ^ 2 := by
    simp [pow_two]
  rw [e1, e2]
  rcases le_or_gt 0 (x * (z.re * x + o)) with h | h
  · left
    have := mul_nonneg hi h
    nlinarith
  · right
    have h1 : z.re * x * (z.re * x + o) ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hr h.le
      linarith [show z.re * x * (z.re * x + o) = z.re * (x * (z.re * x + o)) by ring]
    have h2 : z.re * x * (z.re * x) ≤ -(z.re * x * o) := by linarith
    nlinarith [sq_nonneg (z.im * x), mul_self_nonneg (z.re * x)]

theorem square_flat (x o : ℝ) : -(I * x + (o : ℂ)) ^ 2 = ((x ^ 2 - o ^ 2 : ℝ) : ℂ) -
    ((2 * x * o : ℝ) : ℂ) * I := by
  push_cast
  linear_combination (-(x : ℂ) ^ 2) * I_sq

section Bounds

variable {β : Fin 3 → ℝ} {w M η ε : ℝ}

/-- At a positive prescription the denominator does not vanish on the path. -/
theorem Low.den_ge (h : Low β w M η) (hε : 0 < ε) {z : ℂ} (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) (x : ℝ)
    (κ : Fin 3 → ℝ) :
    min ε η ≤ ‖denC M ε (mk (z * (x : ℂ) + ((∑ i, β i * κ i + w : ℝ) : ℂ)) κ)‖ := by
  rw [denC_mk]
  set o := ∑ i, β i * κ i + w
  have hl := h.le κ
  have hη := h.pos
  have hs := sq3_nonneg κ
  change o ^ 2 + _ ≤ _ at hl
  generalize sq3 κ + M ^ 2 = A at hl ⊢
  rcases square_cases hr hi x o with h | h
  · refine (min_le_left _ _).trans (le_trans ?_ (abs_im_le_norm _))
    have e : (-(z * x + (o : ℂ)) ^ 2 + (A : ℝ) - (ε : ℂ) * I).im =
        (-(z * x + (o : ℂ)) ^ 2).im - ε := by simp
    rw [e, abs_of_nonpos (by linarith)]
    linarith
  · refine (min_le_right _ _).trans (le_trans ?_ (Complex.re_le_norm _))
    have e : (-(z * x + (o : ℂ)) ^ 2 + (A : ℝ) - (ε : ℂ) * I).re =
        (-(z * x + (o : ℂ)) ^ 2).re + A := by simp
    rw [e]
    nlinarith

theorem Low.den_ne (h : Low β w M η) (hε : 0 < ε) {z : ℂ} (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) (x : ℝ)
    (κ : Fin 3 → ℝ) : denC M ε (mk (z * (x : ℂ) + ((∑ i, β i * κ i + w : ℝ) : ℂ)) κ) ≠ 0 :=
  norm_pos_iff.mp ((lt_min hε h.pos).trans_le (h.den_ge hε hr hi x κ))

/-- At a positive prescription the denominator grows quadratically along the path. -/
theorem Low.den_growth (h : Low β w M η) (hε : 0 < ε) (κ : Fin 3 → ℝ) :
    ∃ k, 0 < k ∧ ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → 1 / 2 ≤ ‖z‖ → ∀ x : ℝ, k * (1 + |x|) ^ 2 ≤
      ‖denC M ε (mk (z * (x : ℂ) + ((∑ i, β i * κ i + w : ℝ) : ℂ)) κ)‖ := by
  set o := ∑ i, β i * κ i + w with ho
  set A := sq3 κ + M ^ 2 + ε
  have hA : 0 ≤ A := by have := sq3_nonneg κ; positivity
  set ρ := 4 + 8 * |o| + 8 * A
  have hρ : 1 ≤ ρ := by
    have := abs_nonneg o
    simp only [ρ]
    linarith
  have hm : 0 < min ε η := lt_min hε h.pos
  refine ⟨min (min ε η / (1 + ρ) ^ 2) (1 / 64), by positivity, fun z hr hi hz x => ?_⟩
  have h1 := h.den_ge hε hr hi x κ
  rw [← ho] at h1
  have hx := abs_nonneg x
  rcases le_or_gt |x| ρ with h2 | h2
  · refine le_trans ?_ h1
    calc _ ≤ min ε η / (1 + ρ) ^ 2 * (1 + ρ) ^ 2 := by
          gcongr
          exact min_le_left _ _
      _ = _ := by field_simp
  · have e : denC M ε (mk (z * x + (o : ℂ)) κ) =
        -((z * x + (o : ℂ)) ^ 2 - ((sq3 κ + M ^ 2 : ℝ) - (ε : ℂ) * I)) := by
      rw [denC_mk]
      push_cast
      ring
    have n1 : ‖((sq3 κ + M ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I‖ ≤ A := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hε.le,
        Real.norm_of_nonneg (by have := sq3_nonneg κ; positivity)]
    have n2 : |x| / 2 - |o| ≤ ‖z * x + (o : ℂ)‖ := by
      have := norm_sub_norm_le (z * x) (-(o : ℂ))
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_real, norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs] at this
      nlinarith
    have n3 := norm_sub_norm_le ((z * x + (o : ℂ)) ^ 2) ((sq3 κ + M ^ 2 : ℝ) - (ε : ℂ) * I)
    rw [e, norm_neg]
    refine le_trans ?_ n3
    rw [norm_pow]
    have hr : 4 + 8 * |o| + 8 * A < |x| := h2
    have ho' := abs_nonneg o
    have n4 : |x| / 4 ≤ ‖z * x + (o : ℂ)‖ := by linarith
    have n5 : (|x| / 4) ^ 2 ≤ ‖z * x + (o : ℂ)‖ ^ 2 := pow_le_pow_left₀ (by positivity) n4 2
    have n6 : min (min ε η / (1 + ρ) ^ 2) (1 / 64) * (1 + |x|) ^ 2 ≤ 1 / 64 * (1 + |x|) ^ 2 := by
      gcongr
      exact min_le_right _ _
    nlinarith

/-- After the full rotation the denominator is bounded below uniformly in the prescription. -/
theorem Low.den_flat (h : Low β w M η) (ε x : ℝ) (κ : Fin 3 → ℝ) :
    η * (1 + sq3 κ) + x ^ 2 ≤
      (denC M ε (mk (I * (x : ℂ) + ((∑ i, β i * κ i + w : ℝ) : ℂ)) κ)).re := by
  have hl := h.le κ
  rw [denC_mk, square_flat]
  set o := ∑ i, β i * κ i + w
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul,
    sub_zero]
  linarith

theorem Low.den_flat_ne (h : Low β w M η) (ε x : ℝ) (κ : Fin 3 → ℝ) :
    denC M ε (mk (I * (x : ℂ) + ((∑ i, β i * κ i + w : ℝ) : ℂ)) κ) ≠ 0 := by
  intro h0
  have h1 := h.den_flat ε x κ
  rw [h0, zero_re] at h1
  have := mul_pos h.pos (by linarith [sq3_nonneg κ] : 0 < 1 + sq3 κ)
  linarith [sq_nonneg x]

end Bounds

/-! ### The class -/

/-- The prescription and the shifts of the energies, as functions of a parameter `ω`. -/
structure Route (Ω : Type*) [TopologicalSpace Ω] where
  ε : Ω → ℝ
  c : Ω → Fin 3 → ℝ
  β : Ω → Fin 3 → ℝ
  ε_nonneg : ∀ ω, 0 ≤ ε ω
  ε_le : ∀ ω, ε ω ≤ 1
  ε_cont : Continuous ε
  c_cont : Continuous c
  β_cont : Continuous β

variable {Ω : Type*} [TopologicalSpace Ω]

/-- The loop momenta on the path. -/
abbrev Route.path (R : Route Ω) (ω : Ω) (z : ℂ) (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) : CLoops :=
  tl (R.c ω) (R.β ω) z τ v

variable {m : ℕ} {a : Fin m → Fin 3 → ℤ} {e e' : Fin m → ℕ} {R : Route Ω} {G G' : Ω → CLoops → ℂ}

/-- An integrand that depends holomorphically on the energies on the path, with the decay
exponents `e` on the classes of lines `a`: at a positive prescription along the whole path, and
after the full rotation uniformly in the parameter, with a continuous dependence on it. -/
structure Tilt (R : Route Ω) (a : Fin m → Fin 3 → ℤ) (e : Fin m → ℕ) (G : Ω → CLoops → ℂ) :
    Prop where intro ::
  meas : ∀ ω, Measurable (G ω)
  diff : ∀ ω, 0 < R.ε ω → ∀ h τ v, ∀ z ∈ quarter h, DifferentiableAt ℂ (G ω) (R.path ω z τ v)
  rect : ∀ ω, 0 < R.ε ω → ∀ h v, ∃ K, 0 ≤ K ∧ ∀ z ∈ quarter h, ∀ τ,
    ‖G ω (R.path ω z τ v)‖ ≤ K * majF a e τ
  flat : ∃ K, 0 ≤ K ∧ ∀ ω τ v, ‖G ω (R.path ω I τ v)‖ ≤ K * majF a e (joinMomenta τ v)
  cont : ∀ τ v, Continuous fun ω => G ω (R.path ω I τ v)

theorem Tilt.mono (H : Tilt R a e' G) (he : e ≤ e') : Tilt R a e G where
  meas := H.meas
  diff := H.diff
  rect ω hω h v := (H.rect ω hω h v).imp fun _ hK => ⟨hK.1, fun z hz τ => (hK.2 z hz τ).trans
    (mul_le_mul_of_nonneg_left (majF_anti a he τ) hK.1)⟩
  flat := H.flat.imp fun _ hK => ⟨hK.1, fun ω τ v => (hK.2 ω τ v).trans
    (mul_le_mul_of_nonneg_left (majF_anti a he _) hK.1)⟩
  cont := H.cont

theorem Tilt.mul (H : Tilt R a e G) (H' : Tilt R a e' G') :
    Tilt R a (e + e') fun ω w => G ω w * G' ω w := by
  have key {x y K K' p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ K * p) (h' : y ≤ K' * q) :
      x * y ≤ K * K' * (p * q) :=
    (mul_le_mul h h' hy (hx.trans h)).trans_eq (by ring)
  refine ⟨fun ω => (H.meas ω).mul (H'.meas ω),
    fun ω hω h τ v z hz => (H.diff ω hω h τ v z hz).mul (H'.diff ω hω h τ v z hz),
    fun ω hω h v => ?_, ?_, fun τ v => (H.cont τ v).mul (H'.cont τ v)⟩
  · obtain ⟨K, hK, hb⟩ := H.rect ω hω h v
    obtain ⟨K', hK', hb'⟩ := H'.rect ω hω h v
    refine ⟨K * K', mul_nonneg hK hK', fun z hz τ => ?_⟩
    rw [norm_mul, majF_add]
    exact key (norm_nonneg _) (norm_nonneg _) (hb z hz τ) (hb' z hz τ)
  · obtain ⟨K, hK, hb⟩ := H.flat
    obtain ⟨K', hK', hb'⟩ := H'.flat
    refine ⟨K * K', mul_nonneg hK hK', fun ω τ v => ?_⟩
    rw [norm_mul, majF_add]
    exact key (norm_nonneg _) (norm_nonneg _) (hb ω τ v) (hb' ω τ v)

theorem Tilt.add (H : Tilt R a e G) (H' : Tilt R a e G') :
    Tilt R a e fun ω w => G ω w + G' ω w := by
  refine ⟨fun ω => (H.meas ω).add (H'.meas ω),
    fun ω hω h τ v z hz => (H.diff ω hω h τ v z hz).add (H'.diff ω hω h τ v z hz),
    fun ω hω h v => ?_, ?_, fun τ v => (H.cont τ v).add (H'.cont τ v)⟩
  · obtain ⟨K, hK, hb⟩ := H.rect ω hω h v
    obtain ⟨K', hK', hb'⟩ := H'.rect ω hω h v
    exact ⟨K + K', add_nonneg hK hK', fun z hz τ => ((norm_add_le _ _).trans
      (add_le_add (hb z hz τ) (hb' z hz τ))).trans_eq (add_mul _ _ _).symm⟩
  · obtain ⟨K, hK, hb⟩ := H.flat
    obtain ⟨K', hK', hb'⟩ := H'.flat
    exact ⟨K + K', add_nonneg hK hK', fun ω τ v => ((norm_add_le _ _).trans
      (add_le_add (hb ω τ v) (hb' ω τ v))).trans_eq (add_mul _ _ _).symm⟩

/-- A bounded continuous function of the parameter. -/
theorem Tilt.weight {f : Ω → ℂ} (hf : Continuous f) {B : ℝ} (hB : ∀ ω, ‖f ω‖ ≤ B) :
    Tilt R a 0 fun ω _ => f ω := by
  refine ⟨fun _ => measurable_const, fun _ _ _ _ _ _ _ => differentiableAt_const _,
    fun ω _ h v => ⟨‖f ω‖, norm_nonneg _, fun z _ τ => ?_⟩,
    ⟨max B 0, le_max_right _ _, fun ω τ v => ?_⟩, fun _ _ => hf⟩
  · rw [majF_zero, mul_one]
  · rw [majF_zero, mul_one]
    exact (hB ω).trans (le_max_left _ _)

theorem Tilt.const (z : ℂ) : Tilt R a 0 fun _ _ => z := Tilt.weight continuous_const fun _ => le_rfl

theorem Tilt.const_mul (z : ℂ) (H : Tilt R a e G) : Tilt R a e fun ω w => z * G ω w := by
  simpa using (Tilt.const z).mul H

theorem Tilt.neg (H : Tilt R a e G) : Tilt R a e fun ω w => -G ω w := by
  simpa using H.const_mul (-1)

theorem Tilt.sub (H : Tilt R a e G) (H' : Tilt R a e G') :
    Tilt R a e fun ω w => G ω w - G' ω w := by
  simpa only [sub_eq_add_neg] using H.add H'.neg

theorem Tilt.zero : Tilt R a e fun _ _ => 0 := by
  refine ⟨fun _ => measurable_const, fun _ _ _ _ _ _ _ => differentiableAt_const _,
    fun _ _ _ _ => ⟨0, le_rfl, ?_⟩, ⟨0, le_rfl, ?_⟩, fun _ _ => continuous_const⟩ <;> simp

theorem Tilt.sum {ι : Type*} (s : Finset ι) {G : ι → Ω → CLoops → ℂ}
    (h : ∀ i ∈ s, Tilt R a e (G i)) : Tilt R a e fun ω w => ∑ i ∈ s, G i ω w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tilt.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Tilt.prod {ι : Type*} (s : Finset ι) {G : ι → Ω → CLoops → ℂ} {e : ι → Fin m → ℕ}
    (h : ∀ i ∈ s, Tilt R a (e i) (G i)) :
    Tilt R a (∑ i ∈ s, e i) fun ω w => ∏ i ∈ s, G i ω w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tilt.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Lines -/

/-- The momentum of a line: an integer row and an external momentum that depends continuously on
the parameter and is bounded. The class of the row is `c`, up to a sign. -/
structure Ray (R : Route Ω) (a : Fin m → Fin 3 → ℤ) (j : Fin m) (r : Fin 3 → ℤ)
    (q : Ω → Fin 4 → ℝ) : Prop where
  row : r = a j ∨ r = -a j
  cont : Continuous q
  bdd : ∃ B, ∀ ω, ‖q ω‖ ≤ B

/-- All denominators of a line with the mass `M` are on the safe side of the path. -/
def Safe (R : Route Ω) (r : Fin 3 → ℤ) (q : Ω → Fin 4 → ℝ) (M : ℝ) : Prop :=
  ∃ η, ∀ ω, Low (R.β ω) (height (R.c ω) (R.β ω) r (q ω)) M η

variable {j : Fin m} {r : Fin 3 → ℤ} {q : Ω → Fin 4 → ℝ} {M : ℝ}

theorem Ray.nu_eq (h : Ray R a j r q) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : Fin 3 → E) : nu (linF (a j) ℓ) = nu (linF r ℓ) := by
  rcases h.row with rfl | rfl
  · rfl
  · simp [nu, linF_neg]

theorem abs_le_sq3 (κ : Fin 3 → ℝ) (i : Fin 3) : |κ i| ^ 2 ≤ sq3 κ := by
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun i => κ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem norm_le_sq3 (κ : Fin 3 → ℝ) : ‖κ‖ ^ 2 ≤ sq3 κ := by
  obtain ⟨i, hi⟩ : ∃ i, ‖κ‖ = |κ i| := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty) fun i => ‖κ i‖
    exact ⟨i, by rw [Pi.norm_def]; simpa using
      (congrArg _ (Finset.sup'_eq_sup Finset.univ_nonempty _)).symm.trans hi⟩
  rw [hi]
  exact abs_le_sq3 κ i

theorem norm_mk_le (X : ℂ) (κ : Fin 3 → ℝ) : ‖mk X κ‖ ≤ ‖X‖ + ‖κ‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp
  · have := norm_le_pi_norm κ j
    simp only [QED.ChainProof.RepsIntBB.mk, Fin.cons_succ, norm_real]
    linarith [norm_nonneg X]

/-- **A line factor**: a holomorphic function of the momentum of the line with growth at most
`(1 + |k|) ^ d`, divided by a denominator. -/
theorem Tilt.line (hq : Ray R a j r q) (hs : Safe R r q M) {N : (Fin 4 → ℂ) → ℂ}
    (hN : Differentiable ℂ N) {d : ℕ} (hd : d ≤ 2) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k, ‖N k‖ ≤ C * (1 + ‖k‖) ^ d) :
    Tilt R a (Pi.single j (2 - d)) fun ω w =>
      N (lc r (q ω) w) * (denC M (R.ε ω) (lc r (q ω) w))⁻¹ := by
  obtain ⟨η, hη⟩ := hs
  refine ⟨fun ω => ?_, fun ω hω h τ v z hz => ?_, fun ω hω h v => ?_, ?_, fun τ v => ?_⟩
  · have hl := (differentiable_lc r (q ω)).continuous.measurable
    exact (hN.continuous.measurable.comp hl).mul
      (((differentiable_denC M (R.ε ω)).continuous.measurable.comp hl).inv)
  · have hl := differentiable_lc r (q ω) (R.path ω z τ v)
    refine ((hN _).comp _ hl).mul (((differentiable_denC M (R.ε ω) _).comp _ hl).inv ?_)
    simp only [Function.comp_apply]
    rw [Route.path, lc_tl]
    exact (hη ω).den_ne hω hz.1 hz.2.1 _ _
  · obtain ⟨k, hk, hg⟩ := (hη ω).den_growth hω (spat r (q ω) v)
    set o : ℝ := ∑ i, R.β ω i * spat r (q ω) v i + height (R.c ω) (R.β ω) r (q ω)
    set A := 1 + |h| + |o| + ‖spat r (q ω) v‖
    have hA : 0 ≤ A := by positivity
    refine ⟨C * A ^ d / k, by positivity, fun z hz τ => ?_⟩
    rw [Route.path, lc_tl, majF_single, hq.nu_eq, norm_mul, norm_inv]
    set x := linF r τ
    have h1 := hg z hz.1 hz.2.1 hz.2.2.1 x
    have hx := abs_nonneg x
    have h2 : 1 + ‖mk (z * (x : ℂ) + (o : ℂ)) (spat r (q ω) v)‖ ≤ A * (1 + |x|) := by
      refine (add_le_add_right ((norm_mk_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
        _).trans ?_
      rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h3 : ‖z‖ * |x| ≤ |h| * |x| :=
        mul_le_mul_of_nonneg_right (hz.2.2.2.trans (le_abs_self h)) hx
      have h4 := mul_nonneg (abs_nonneg o) hx
      have h5 := mul_nonneg (norm_nonneg (spat r (q ω) v)) hx
      have h6 := abs_nonneg h
      simp only [A]
      nlinarith
    have h3 : ‖N (mk (z * (x : ℂ) + (o : ℂ)) (spat r (q ω) v))‖ ≤ C * (A * (1 + |x|)) ^ d :=
      (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 d) hC)
    have hn : nu x = 1 + |x| := rfl
    rw [hn]
    calc _ ≤ C * (A * (1 + |x|)) ^ d * (k * (1 + |x|) ^ 2)⁻¹ :=
          mul_le_mul h3 (inv_anti₀ (by positivity) h1) (by positivity) (by positivity)
      _ = _ := by
          have e : (1 + |x|) ^ 2 = (1 + |x|) ^ d * (1 + |x|) ^ (2 - d) := by
            rw [← pow_add, Nat.add_sub_cancel' hd]
          have h0 : (1 + |x|) ≠ 0 := by positivity
          rw [e, mul_pow]
          field_simp
  · obtain ⟨B, hB⟩ := hq.bdd
    rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
    · exact ⟨0, le_rfl, fun ω => hΩ.elim ω⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ω₀)
    have hη0 := (hη ω₀).pos
    set c := 3 * (1 + B) + 4 * (1 + |M|)
    have hc : 0 ≤ c := by positivity
    refine ⟨C * c ^ 2 / η, by positivity, fun ω τ v => ?_⟩
    rw [Route.path, lc_tl, majF_single, hq.nu_eq, norm_mul, norm_inv]
    set κ := spat r (q ω) v with hκ
    set x := linF r τ
    have hl := (hη ω).den_flat (R.ε ω) x κ
    have ho := (hη ω).le κ
    set o : ℝ := ∑ i, R.β ω i * κ i + height (R.c ω) (R.β ω) r (q ω)
    have hs0 := sq3_nonneg κ
    set σ := Real.sqrt (1 + x ^ 2 + sq3 κ)
    have hσ : σ ^ 2 = 1 + x ^ 2 + sq3 κ := Real.sq_sqrt (by positivity)
    have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by positivity)
    have h1 : 1 ≤ σ := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
    have hx : |x| ≤ σ := abs_le_of_sq_le_sq (by nlinarith) hσ0.le
    have hk : ‖κ‖ ≤ σ := le_of_sq_le_sq (by nlinarith [norm_le_sq3 κ, sq_nonneg x]) hσ0.le
    have hoσ : |o| ≤ (1 + |M|) * σ := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h2 : o ^ 2 ≤ sq3 κ + M ^ 2 := by nlinarith
      have h3 : M ^ 2 = |M| ^ 2 := (sq_abs M).symm
      have h4 := abs_nonneg M
      have h5 : sq3 κ ≤ σ ^ 2 := by nlinarith [sq_nonneg x]
      have h6 : 1 ≤ σ ^ 2 := by nlinarith
      calc o ^ 2 ≤ sq3 κ + |M| ^ 2 := by rw [← h3]; exact h2
        _ ≤ σ ^ 2 + |M| ^ 2 * σ ^ 2 := by nlinarith [sq_nonneg |M|]
        _ ≤ ((1 + |M|) * σ) ^ 2 := by nlinarith [mul_nonneg h4 (sq_nonneg σ)]
    have hd1 : η * σ ^ 2 ≤ ‖denC M (R.ε ω) (mk (I * (x : ℂ) + (o : ℂ)) κ)‖ := by
      refine le_trans ?_ (hl.trans (Complex.re_le_norm _))
      rw [hσ]
      nlinarith [(hη ω).le_one, sq_nonneg x]
    have hn : nu (linF r (joinMomenta τ v)) ≤ c * σ := by
      have e : linF r (joinMomenta τ v) =
          (Fin.cons x (κ - Fin.tail (q ω)) : Fin 4 → ℝ) := by
        rw [linF_cons, hκ, spat, add_sub_cancel_right]
        exact congrArg₂ Fin.cons (linF_real r τ).symm rfl
      have h2 : ‖Fin.tail (q ω)‖ ≤ B := (pi_norm_le_iff_of_nonneg hB0).mpr fun i =>
        (norm_le_pi_norm (q ω) i.succ).trans (hB ω)
      have h3 : ‖(Fin.cons x (κ - Fin.tail (q ω)) : Fin 4 → ℝ)‖ ≤ |x| + (‖κ‖ + B) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
        refine Fin.cases ?_ (fun i => ?_) μ
        · simp only [Fin.cons_zero, Real.norm_eq_abs]
          linarith [norm_nonneg κ]
        · simp only [Fin.cons_succ]
          refine (norm_le_pi_norm (κ - Fin.tail (q ω)) i).trans ((norm_sub_le _ _).trans ?_)
          linarith [abs_nonneg x]
      rw [e, nu]
      have h4 : B ≤ B * σ := le_mul_of_one_le_right hB0 h1
      have h5 := mul_nonneg (abs_nonneg M) hσ0.le
      have h6 := mul_nonneg hB0 hσ0.le
      simp only [c]
      nlinarith
    have hkn : 1 + ‖mk (I * (x : ℂ) + (o : ℂ)) κ‖ ≤ c * σ := by
      have h2 := (norm_mk_le (I * (x : ℂ) + (o : ℂ)) κ).trans
        (add_le_add_left (norm_add_le _ _) _)
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs] at h2
      have h5 := mul_nonneg (abs_nonneg M) hσ0.le
      have h6 := mul_nonneg hB0 hσ0.le
      simp only [c]
      nlinarith
    have hnp := nu_pos (linF r (joinMomenta τ v))
    calc _ ≤ C * (c * σ) ^ d * (η * σ ^ 2)⁻¹ :=
          mul_le_mul ((hb _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hkn d) hC)) (inv_anti₀ (by positivity) hd1)
            (by positivity) (by positivity)
      _ = C * c ^ 2 / η * ((c * σ) ^ (2 - d))⁻¹ := by
          have hc0 : c ≠ 0 := by
            have : 0 < c := by positivity
            exact this.ne'
          have e : (c * σ) ^ 2 = (c * σ) ^ d * (c * σ) ^ (2 - d) := by
            rw [← pow_add, Nat.add_sub_cancel' hd]
          have e' : c ^ 2 * σ ^ 2 = (c * σ) ^ d * (c * σ) ^ (2 - d) := by rw [← e, mul_pow]
          have : (c * σ) ^ (2 - d) ≠ 0 := by positivity
          field_simp
          linear_combination (-C) * e'
      _ ≤ _ := by
          gcongr
  · have hp : Continuous fun ω => lc r (q ω) (R.path ω I τ v) := by
      have h1 : Continuous fun ω => R.path ω I τ v :=
        continuous_tl.comp (f := fun ω => (R.c ω, R.β ω, I, τ, v))
          (R.c_cont.prodMk (R.β_cont.prodMk continuous_const))
      have h2 : Continuous fun ω => cv (q ω) := continuous_pi fun μ =>
        continuous_ofReal.comp ((continuous_apply μ).comp hq.cont)
      refine Continuous.add (continuous_finsetSum _ fun s _ => ?_) h2
      exact Continuous.const_smul ((continuous_apply s).comp h1) ((r s : ℤ) : ℂ)
    refine (hN.continuous.comp hp).mul (Continuous.inv₀ ?_ fun ω => ?_)
    · unfold denC
      have h3 : Continuous fun ω => dotC (lc r (q ω) (R.path ω I τ v))
          (lc r (q ω) (R.path ω I τ v)) := (differentiable_dotC).continuous.comp hp
      exact (h3.add continuous_const).sub ((continuous_ofReal.comp R.ε_cont).mul continuous_const)
    · rw [Route.path, lc_tl]
      exact (hη ω).den_flat_ne _ _ _

theorem Tilt.inv (hq : Ray R a j r q) (hs : Safe R r q M) :
    Tilt R a (Pi.single j 2) fun ω w => (denC M (R.ε ω) (lc r (q ω) w))⁻¹ := by
  simpa using Tilt.line hq hs (N := fun _ => 1) (differentiable_const _) (d := 0) (by norm_num)
    zero_le_one (by simp)

theorem Tilt.coord (hq : Ray R a j r q) (hs : Safe R r q M) (μ : Fin 4) :
    Tilt R a (Pi.single j 1) fun ω w =>
      lc r (q ω) w μ * (denC M (R.ε ω) (lc r (q ω) w))⁻¹ :=
  Tilt.line hq hs (N := fun k => k μ) (differentiable_apply μ) (d := 1) (by norm_num) zero_le_one
    fun k => by
      rw [one_mul, pow_one]
      linarith [norm_le_pi_norm k μ]

/-! ### Bounded factors that depend on the square of a momentum -/

/-- A function `Φ ε s` of the square `s` of a momentum on the path which is bounded and holomorphic
there; `g` is the largest value of `-Re s` after the full rotation. -/
structure Mild (g : ℝ) (Φ : ℝ → ℂ → ℂ) : Prop where intro ::
  meas : ∀ ε, Measurable (Φ ε)
  diff : ∀ ε, 0 < ε → ε ≤ 1 → ∀ s : ℂ, s.im ≤ 0 ∨ -g ≤ s.re → DifferentiableAt ℂ (Φ ε) s
  bdd : ∀ ε, 0 < ε → ε ≤ 1 → ∃ K, ∀ s : ℂ, s.im ≤ 0 ∨ -g ≤ s.re → ‖Φ ε s‖ ≤ K
  flat : ∃ K, ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ s : ℂ, -g ≤ s.re → ‖Φ ε s‖ ≤ K
  cont : ContinuousOn (fun x : ℝ × ℂ => Φ x.1 x.2) (Set.Icc 0 1 ×ˢ {s | -g ≤ s.re})

theorem Low.square {β : Fin 3 → ℝ} {w η : ℝ} (h : Low β w M η) {z : ℂ} (hr : 0 ≤ z.re)
    (hi : 0 ≤ z.im) (x : ℝ) (κ : Fin 3 → ℝ) :
    let k := mk (z * (x : ℂ) + ((∑ i, β i * κ i + w : ℝ) : ℂ)) κ
    (dotC k k).im ≤ 0 ∨ -M ^ 2 ≤ (dotC k k).re := by
  intro k
  have hl := h.le κ
  have := mul_nonneg h.pos.le (by linarith [sq3_nonneg κ] : 0 ≤ 1 + sq3 κ)
  simp only [k, dotC_mk, add_im, add_re, ofReal_im, ofReal_re, add_zero]
  exact (square_cases hr hi x _).imp id fun h => by linarith

theorem Low.square_flat {β : Fin 3 → ℝ} {w η : ℝ} (h : Low β w M η) (x : ℝ) (κ : Fin 3 → ℝ) :
    let k := mk (I * (x : ℂ) + ((∑ i, β i * κ i + w : ℝ) : ℂ)) κ;
    -M ^ 2 ≤ (dotC k k).re := by
  intro k
  have hl := h.le κ
  have := mul_nonneg h.pos.le (by linarith [sq3_nonneg κ] : 0 ≤ 1 + sq3 κ)
  simp only [k, dotC_mk, Link.square_flat, add_re, sub_re, ofReal_re, mul_re, I_re, I_im,
    ofReal_im, mul_zero, zero_mul, sub_zero]
  nlinarith [sq_nonneg x]

theorem Ray.path_cont (hq : Ray R a j r q) (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    Continuous fun ω => lc r (q ω) (R.path ω I τ v) := by
  have h1 : Continuous fun ω => R.path ω I τ v :=
    continuous_tl.comp (f := fun ω => (R.c ω, R.β ω, I, τ, v))
      (R.c_cont.prodMk (R.β_cont.prodMk continuous_const))
  have h2 : Continuous fun ω => cv (q ω) := continuous_pi fun μ =>
    continuous_ofReal.comp ((continuous_apply μ).comp hq.cont)
  refine Continuous.add (continuous_finsetSum _ fun s _ => ?_) h2
  exact Continuous.const_smul ((continuous_apply s).comp h1) ((r s : ℤ) : ℂ)

theorem Tilt.mild {Φ : ℝ → ℂ → ℂ} (hq : Ray R a j r q) (hs : Safe R r q M)
    (hΦ : Mild (M ^ 2) Φ) :
    Tilt R a 0 fun ω w => Φ (R.ε ω) (dotC (lc r (q ω) w) (lc r (q ω) w)) := by
  obtain ⟨η, hη⟩ := hs
  have hdot (ω : Ω) : Differentiable ℂ fun w => dotC (lc r (q ω) w) (lc r (q ω) w) :=
    differentiable_dotC.comp (differentiable_lc r (q ω))
  refine ⟨fun ω => (hΦ.meas _).comp (hdot ω).continuous.measurable, fun ω hω h τ v z hz => ?_,
    fun ω hω h v => ?_, ?_, fun τ v => ?_⟩
  · refine DifferentiableAt.comp _ (hΦ.diff _ hω (R.ε_le ω) _ ?_) (hdot ω _)
    rw [Route.path, lc_tl]
    exact (hη ω).square hz.1 hz.2.1 _ _
  · obtain ⟨K, hK⟩ := hΦ.bdd _ hω (R.ε_le ω)
    refine ⟨max K 0, le_max_right _ _, fun z hz τ => ?_⟩
    rw [majF_zero, mul_one]
    refine (hK _ ?_).trans (le_max_left _ _)
    rw [Route.path, lc_tl]
    exact (hη ω).square hz.1 hz.2.1 _ _
  · obtain ⟨K, hK⟩ := hΦ.flat
    refine ⟨max K 0, le_max_right _ _, fun ω τ v => ?_⟩
    rw [majF_zero, mul_one]
    refine (hK _ (R.ε_nonneg ω) (R.ε_le ω) _ ?_).trans (le_max_left _ _)
    rw [Route.path, lc_tl]
    exact (hη ω).square_flat _ _
  · refine hΦ.cont.comp_continuous (f := fun ω => (R.ε ω, dotC (lc r (q ω) (R.path ω I τ v))
      (lc r (q ω) (R.path ω I τ v)))) (R.ε_cont.prodMk
      (differentiable_dotC.continuous.comp (hq.path_cont τ v))) fun ω => ?_
    refine ⟨⟨R.ε_nonneg ω, R.ε_le ω⟩, ?_⟩
    change -M ^ 2 ≤ _
    rw [Route.path, lc_tl]
    exact (hη ω).square_flat _ _

/-! ### Integration -/

/-- The integrand after the full rotation. -/
noncomputable def turned (R : Route Ω) (G : Ω → CLoops → ℂ) (ω : Ω) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  G ω (R.path ω I (fun s => ℓ s 0) fun s => Fin.tail (ℓ s))

theorem turned_join (ω : Ω) (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    turned R G ω (joinMomenta τ v) = G ω (R.path ω I τ v) := by
  simp [turned, joinMomenta]

theorem Tilt.turned_meas (H : Tilt R a e G) (ω : Ω) : Measurable (turned R G ω) := by
  refine (H.meas ω).comp (Continuous.measurable ?_)
  exact continuous_tl.comp (f := fun ℓ : Fin 3 → Fin 4 → ℝ =>
    (R.c ω, R.β ω, I, (fun s => ℓ s 0), fun s => Fin.tail (ℓ s))) (by unfold Fin.tail; fun_prop)

theorem Tilt.turned_le (H : Tilt R a e G) :
    ∃ K, 0 ≤ K ∧ ∀ ω ℓ, ‖turned R G ω ℓ‖ ≤ K * majF a e ℓ := by
  obtain ⟨K, hK, hb⟩ := H.flat
  refine ⟨K, hK, fun ω ℓ => (hb ω _ _).trans (le_of_eq ?_)⟩
  refine congrArg (fun x => K * majF a e x) (funext fun s => ?_)
  exact Fin.cons_self_tail (ℓ s)

/-- The majorant with the exponents `e` is integrable over the loop momenta and over the loop
energies. -/
structure Fair (a : Fin m → Fin 3 → ℤ) (e : Fin m → ℕ) : Prop where
  four : Integrable (majF (E := Fin 4 → ℝ) a e)
  real : Integrable (majF (E := ℝ) a e)

theorem fair_of_crit (hc : BasisCrit a e 5) : Fair a e :=
  ⟨integrable_majF_four a e hc, integrable_majF_real a e hc (by norm_num)⟩

theorem integrable_majF_third {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]
    (hc : BasisCrit a (fun x => e x * 3) 13) (hd : (Module.finrank ℝ E : ℝ) < 13 / 3)
    (hE : ∀ M : Matrix (Fin 3) (Fin 3) ℤ, |M.det| = 1 →
      |LinearMap.det (QED.TwoLoop.JointIntegralInvariance.matrixAct E M)| = 1) :
    Integrable (majF (E := E) a e) := by
  classical
  have hg : Integrable fun y : E => nu y ^ (-(13 / 3) : ℝ) := integrable_one_add_norm hd
  set Bs := (Finset.univ : Finset (Tri m)).filter fun t => Sorted3 t ∧ triDet a t ≠ 0
  have hI : Integrable fun ℓ : Fin 3 → E =>
      ∑ t ∈ Bs, ∏ p, nu (linF (a (triRow t p)) ℓ) ^ (-(13 / 3) : ℝ) :=
    integrable_finsetSum _ fun t ht => integrable_basis a t
      (hc.2 t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2).1 hE hg
  refine hI.mono' (continuous_majF a e).aestronglyMeasurable (Eventually.of_forall fun ℓ => ?_)
  obtain ⟨t, hs, ht, hmin⟩ := exists_min_basis a hc.1 ℓ
  obtain ⟨c, hcg⟩ := (hc.2 t hs ht).2
  have h0 : 0 ≤ majF a e ℓ := Finset.prod_nonneg fun x _ => by
    have := nu_pos (linF (a x) ℓ); positivity
  have hn (p : Fin 3) : 0 < nu (linF (a (triRow t p)) ℓ) := nu_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  have h1 : majF a e ℓ ^ 3 ≤ (∏ p, nu (linF (a (triRow t p)) ℓ) ^ (-(13 / 3) : ℝ)) ^ 3 := by
    refine (le_of_eq ?_).trans ((majF_le a _ 13 t c hcg ℓ hmin).trans (le_of_eq ?_))
    · simp only [majF, ← Finset.prod_pow, inv_pow, pow_mul]
    · rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hn p).le,
        ← Real.rpow_neg (hn p).le]
      norm_num
  have h2 := le_of_pow_le_pow_left₀ three_ne_zero
    (Finset.prod_nonneg fun p _ => (Real.rpow_pos_of_pos (hn p) _).le) h1
  refine h2.trans ?_
  exact Finset.single_le_sum
    (f := fun t => ∏ p, nu (linF (a (triRow t p)) ℓ) ^ (-(13 / 3) : ℝ))
    (fun t _ => Finset.prod_nonneg fun p _ => (Real.rpow_pos_of_pos (nu_pos _) _).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht⟩)

/-- The criterion with exponents in units of one third. -/
theorem fair_of_third (hc : BasisCrit a (fun x => e x * 3) 13) : Fair a e := by
  refine ⟨integrable_majF_third hc (by simp; norm_num) fun M hM => ?_,
    integrable_majF_third hc (by simp; norm_num) fun M hM => ?_⟩
  · rw [QED.TwoLoop.JointIntegralInvariance.det_matrixAct_pi, abs_pow]
    have : |((M.det : ℤ) : ℝ)| = 1 := by exact_mod_cast hM
    rw [this, one_pow]
  · rw [QED.TwoLoop.JointIntegralInvariance.det_matrixAct_real]
    exact_mod_cast hM

theorem Tilt.turned_integrable_of (H : Tilt R a e G) (hc : Fair a e) (ω : Ω) :
    Integrable (turned R G ω) := by
  obtain ⟨K, _, hb⟩ := H.turned_le
  exact ((hc.four).const_mul K).mono' (H.turned_meas ω).aestronglyMeasurable
    (Eventually.of_forall (hb ω))

/-- The rotated integral depends continuously on the parameter, also where the prescription
vanishes. -/
theorem Tilt.continuous_integral_of [FirstCountableTopology Ω] (H : Tilt R a e G)
    (hc : Fair a e) : Continuous fun ω => ∫ ℓ, turned R G ω ℓ := by
  obtain ⟨K, _, hb⟩ := H.turned_le
  exact continuous_of_dominated (fun ω => (H.turned_meas ω).aestronglyMeasurable)
    (fun ω => Eventually.of_forall (hb ω)) ((hc.four).const_mul K)
    (Eventually.of_forall fun ℓ => H.cont _ _)

theorem rotRect_quarter {h : ℝ} {z : ℂ} (hz : z ∈ rotRect h) : z ∈ quarter (2 + |h|) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine ⟨by linarith, h3, h1.trans (Complex.re_le_norm z), (norm_le_abs_re_add_abs_im z).trans ?_⟩
  rw [abs_of_nonneg (by linarith), abs_of_nonneg h3]
  linarith [le_abs_self h]

/-- **The full rotation at fixed spatial momenta.** -/
theorem Tilt.rotate_of (H : Tilt R a e G) (hc : Fair a e) {ω : Ω} (hω : 0 < R.ε ω)
    (v : Fin 3 → Fin 3 → ℝ) :
    ∫ τ, G ω (fun s => cv (joinMomenta τ v s)) =
      I ^ 3 * ∫ τ, turned R G ω (joinMomenta τ v) := by
  set f : ℂ → (Fin 3 → ℝ) → ℂ := fun z τ => G ω (R.path ω z τ v)
  have hom (z : ℂ) (τ : Fin 3 → ℝ) (r : ℝ) (_ : 0 < r) : f z (r • τ) = f (r * z) τ := by
    simp only [f, Route.path, tl_smul]
  have hg := hc.real
  have hm (z : ℂ) : AEStronglyMeasurable (f z) := by
    refine ((H.meas ω).comp (Continuous.measurable ?_)).aestronglyMeasurable
    exact continuous_tl.comp (f := fun τ => (R.c ω, R.β ω, z, τ, v)) (by fun_prop)
  have hd (h : ℝ) (τ : Fin 3 → ℝ) (z : ℂ) (hz : z ∈ quarter h) :
      DifferentiableAt ℂ (fun w => f w τ) z :=
    DifferentiableAt.comp (g := G ω) (f := fun w => R.path ω w τ v) z (H.diff ω hω h τ v z hz)
      (differentiableAt_tl _ _ τ v z)
  have e0 : ∫ τ, G ω (fun s => cv (joinMomenta τ v s)) = ∫ τ, f 1 τ := by
    simp only [f, Route.path, tl_one]
    exact (integral_add_right_eq_self (μ := volume)
      (fun τ : Fin 3 → ℝ => G ω fun s => cv (joinMomenta τ v s)) _).symm
  have step (s : ℝ) (hs : 0 < s) : ∫ τ, f 1 τ = scaledIntegral f (((s⁻¹ : ℝ) : ℂ) + I) := by
    obtain ⟨K, _, hb⟩ := H.rect ω hω (2 + |s + 1|) v
    have h1 := integral_eq_rotate hom (h := s + 1) (by linarith) (hg.const_mul K)
      (fun z hz τ => hb z (rotRect_quarter hz) τ)
      (fun τ z hz => hd _ τ z (rotRect_quarter hz)) (fun z _ => hm z) hs (by linarith)
    rw [h1]
    change scaledIntegral f (1 + s * I) = _
    rw [← scaledIntegral_mul_ofReal hom (1 + s * I) (inv_pos.mpr hs)]
    congr 1
    have : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    push_cast
    field_simp
  have hz : Tendsto (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ) + I) atTop (𝓝 I) := by
    have := (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa using this.add_const I
  have hI : I ∈ quarter 2 := by
    refine ⟨by simp, by simp, ?_, ?_⟩ <;> rw [norm_I] <;> norm_num
  have hq : ∀ᶠ s : ℝ in atTop, ((s⁻¹ : ℝ) : ℂ) + I ∈ quarter 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have h0 : 0 ≤ s⁻¹ := by positivity
    have h1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    refine ⟨by simpa using by linarith, by simp, ?_, ?_⟩
    · have := abs_im_le_norm (((s⁻¹ : ℝ) : ℂ) + I)
      simp only [add_im, ofReal_im, I_im, zero_add, abs_one] at this
      linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_real, norm_I, Real.norm_of_nonneg h0]
      linarith
  have hlim : Tendsto (fun s : ℝ => scaledIntegral f (((s⁻¹ : ℝ) : ℂ) + I)) atTop
      (𝓝 (scaledIntegral f I)) := by
    obtain ⟨K, _, hb⟩ := H.rect ω hω 2 v
    refine (hz.pow 3).mul (tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => hm _) ?_ (hg.const_mul K) (Eventually.of_forall fun τ => ?_))
    · filter_upwards [hq] with s hs
      exact Eventually.of_forall (hb _ hs)
    · exact ((hd 2 τ I hI).continuousAt.tendsto).comp hz
  have e1 : ∫ τ, f 1 τ = scaledIntegral f I := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact step s hs
  rw [e0, e1]
  simp only [scaledIntegral, turned_join, f]

/-- **The energy-first integral at a positive prescription exists.** -/
theorem Tilt.integrable_of (H : Tilt R a e G) (hc : Fair a e) {ω : Ω} (hω : 0 < R.ε ω) :
    jointEnergyFirstIntegrable 3 fun ℓ => G ω fun s => cv (ℓ s) := by
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨K, _, hb⟩ := H.rect ω hω 1 v
    have h1 : Integrable fun τ => G ω (R.path ω 1 τ v) := by
      refine (hc.real.const_mul K).mono' ?_
        (Eventually.of_forall (hb 1 ⟨by simp, by simp, by norm_num, by simp⟩))
      refine ((H.meas ω).comp (Continuous.measurable ?_)).aestronglyMeasurable
      exact continuous_tl.comp (f := fun τ => (R.c ω, R.β ω, 1, τ, v)) (by fun_prop)
    simp only [Route.path, tl_one] at h1
    have h2 := h1.comp_add_right (-lift (R.c ω) (R.β ω) v)
    simp only [neg_add_cancel_right] at h2
    exact h2
  · have h1 := (integrable_integral_join (H.turned_integrable_of hc ω)).const_mul (I ^ 3)
    simp only [← H.rotate_of hc hω] at h1
    exact h1

/-- **The energy-first integral is the absolutely convergent rotated integral.** -/
theorem Tilt.integral_eq_of (H : Tilt R a e G) (hc : Fair a e) {ω : Ω} (hω : 0 < R.ε ω) :
    jointEnergyFirstIntegral 3 (fun ℓ => G ω fun s => cv (ℓ s)) =
      I ^ 3 * ∫ ℓ, turned R G ω ℓ := by
  change ∫ v, ∫ τ, G ω (fun s => cv (joinMomenta τ v s)) = _
  simp only [H.rotate_of hc hω]
  rw [integral_const_mul, integral_join (H.turned_integrable_of hc ω)]

/-! ### The four statements under the integral criterion -/

theorem Tilt.turned_integrable (H : Tilt R a e G) (hc : BasisCrit a e 5) (ω : Ω) :
    Integrable (turned R G ω) := H.turned_integrable_of (fair_of_crit hc) ω

theorem Tilt.continuous_integral [FirstCountableTopology Ω] (H : Tilt R a e G)
    (hc : BasisCrit a e 5) : Continuous fun ω => ∫ ℓ, turned R G ω ℓ :=
  H.continuous_integral_of (fair_of_crit hc)

theorem Tilt.integrable (H : Tilt R a e G) (hc : BasisCrit a e 5) {ω : Ω} (hω : 0 < R.ε ω) :
    jointEnergyFirstIntegrable 3 fun ℓ => G ω fun s => cv (ℓ s) :=
  H.integrable_of (fair_of_crit hc) hω

theorem Tilt.integral_eq (H : Tilt R a e G) (hc : BasisCrit a e 5) {ω : Ω} (hω : 0 < R.ε ω) :
    jointEnergyFirstIntegral 3 (fun ℓ => G ω fun s => cv (ℓ s)) = I ^ 3 * ∫ ℓ, turned R G ω ℓ :=
  H.integral_eq_of (fair_of_crit hc) hω

end QED.FourLoop.Link

end
