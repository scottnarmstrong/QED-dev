/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundReal
public import QED.FourLoop.SetFourA.Num.LoopHolo

/-!
# Holomorphy of the complex integrand

`Regular M r w` collects the conditions under which all factors of `weightedC` are holomorphic: the
square roots and logarithms avoid their cuts and the denominators have no zeros. It is an open
condition (`Regular.eventually`), and it gives differentiability in all variables together
(`differentiableAt_weightedC`).
-/

@[expose] public section

open Complex Equiv Filter Topology

namespace QED.FourLoop.SetFourA.Num.Bound

/-! ### Regular points -/

/-- All factors of the integrand are holomorphic at this point. -/
structure Regular (M r w : ℂ) : Prop where
  /-- The square roots and the logarithms avoid the cut. -/
  side : ∀ k, ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4), 1 + v * sideC M r w k ^ 2 ∈ slitPlane
  /-- The long side does not vanish. -/
  long : longRatio r w ≠ 0
  /-- The denominators of the angle remainders do not vanish. -/
  angle : ∀ σ : Perm (Fin 3), AngleRegular
    (decay (sideC M r w (σ 0)) * decay (sideC M r w (σ 1))) (cosineC r w (σ 2))
  /-- The denominators of the loop integrals do not vanish. -/
  loop : ∀ σ : Perm (Fin 3), LoopRegular (sideC M r w (σ 0) ^ 2) (sideC M r w (σ 1) ^ 2)
    (sideC M r w (σ 2) ^ 2)

theorem lengthSquares_eq (M r w : ℂ) (k : Fin 3) : lengthSquares M r w k = sideC M r w k ^ 2 := by
  fin_cases k <;> rfl

/-- The condition of the cuts for one length. -/
theorem slit_of_side {Q : ℂ} (h : 0 < Q.re ∨ |Q.im| ≤ 1) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 4)) : 1 + v * Q ^ 2 ∈ slitPlane := by
  have hre : (1 + v * Q ^ 2).re = 1 + v * (Q.re ^ 2 - Q.im ^ 2) := by
    rw [add_re, one_re, re_ofReal_mul, pow_two, mul_re]
    ring
  have him : (1 + v * Q ^ 2).im = v * (2 * Q.re * Q.im) := by
    rw [add_im, one_im, im_ofReal_mul, pow_two, mul_im]
    ring
  have key : Q.im ^ 2 ≤ 1 → 1 + v * Q ^ 2 ∈ slitPlane := by
    intro h1
    rw [mem_slitPlane_iff]
    left
    rw [hre]
    have a := mul_le_mul_of_nonneg_left h1 hv.1
    have b := mul_nonneg hv.1 (sq_nonneg Q.re)
    linarith [hv.2]
  rcases h with h | h
  · by_cases h0 : v * (2 * Q.re * Q.im) = 0
    · rcases mul_eq_zero.1 h0 with h1 | h1
      · rw [h1]
        simp
      · have : Q.im = 0 := (mul_eq_zero.1 h1).resolve_left (by positivity)
        exact key (by rw [this]; norm_num)
    · rw [mem_slitPlane_iff]
      right
      rwa [him]
  · refine key ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h

theorem PairBound.regular {Q₁ Q₂ t : ℂ} {κ ζ T Ω : ℝ} (h : PairBound Q₁ Q₂ t κ ζ T Ω) (hκ : 0 < κ)
    (hζ : 0 < ζ) : AngleRegular (decay Q₁ * decay Q₂) t := by
  intro v hv
  refine norm_pos_iff.1 (lt_of_lt_of_le ?_ (h.denominator v hv))
  have : 0 < 1 - ‖decay Q₁ * decay Q₂‖ * v :=
    one_sub_mul_pos (norm_nonneg _) (h.product.trans_lt (by linarith)) hv
  positivity

/-- Regularity from the estimates of a domain. -/
theorem regular_of_bounds {M r w : ℂ} {κ ζ T Ω κ' U q S : ℝ}
    (hs : ∀ k, 0 < (sideC M r w k).re ∨ |(sideC M r w k).im| ≤ 1) (hL : longRatio r w ≠ 0)
    (he : ElectronBound M r w κ ζ T Ω) (hκ : 0 < κ) (hζ : 0 < ζ)
    (hl : LoopDomain κ' U q S (lengthSquares M r w)) : Regular M r w := by
  refine ⟨fun k v hv ↦ slit_of_side (hs k) hv, hL, fun σ ↦ (he.order σ).regular hκ hζ, fun σ ↦ ?_⟩
  simpa only [lengthSquares_eq] using hl.regular σ

theorem continuous_longRatio : Continuous fun v : ℂ × ℂ × ℂ ↦ longRatio v.2.1 v.2.2 := by
  unfold longRatio
  fun_prop

theorem differentiable_sideC (k : Fin 3) :
    Differentiable ℂ fun v : ℂ × ℂ × ℂ ↦ sideC v.1 v.2.1 v.2.2 k := by
  fin_cases k <;> simp only [sideC, longRatio, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

theorem differentiableAt_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ}
    {x : E} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (h : g x ≠ 0) :
    DifferentiableAt ℂ (fun y ↦ f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem differentiableAt_cosineC {r w : ℂ} (h : longRatio r w ≠ 0) (k : Fin 3) (M : ℂ) :
    DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ cosineC v.2.1 v.2.2 k) (M, r, w) := by
  have hL : DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ 2 * longRatio v.2.1 v.2.2) (M, r, w) := by
    unfold longRatio
    fun_prop
  have h2 : (fun v : ℂ × ℂ × ℂ ↦ 2 * longRatio v.2.1 v.2.2) (M, r, w) ≠ 0 :=
    mul_ne_zero two_ne_zero h
  fin_cases k
  · have n : DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ v.2.1 ^ 2 * (1 - v.2.2 ^ 2)) (M, r, w) := by
      fun_prop
    exact (differentiableAt_quotient n hL h2).const_add (-1)
  · have n : DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ v.2.1 * (1 - v.2.2 ^ 2)) (M, r, w) := by
      fun_prop
    have m : DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ -v.2.2) (M, r, w) := by fun_prop
    exact m.sub (differentiableAt_quotient n hL h2)
  · change DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ cosShortMiddle v.2.1 v.2.2) (M, r, w)
    unfold cosShortMiddle
    fun_prop

variable {M r w : ℂ}

theorem Regular.decay_side (h : Regular M r w) (k : Fin 3) :
    DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ decay (sideC v.1 v.2.1 v.2.2 k)) (M, r, w) := by
  refine DifferentiableAt.comp (M, r, w) (g := decay) ?_ (differentiable_sideC k _)
  refine differentiableAt_decay ?_
  have := h.side k (1 / 4) ⟨by norm_num, le_rfl⟩
  convert this using 2
  push_cast
  ring

/-- **Regularity is an open condition.** -/
theorem Regular.eventually (h : Regular M r w) :
    ∀ᶠ v : ℂ × ℂ × ℂ in 𝓝 (M, r, w), Regular v.1 v.2.1 v.2.2 := by
  have e₁ : ∀ᶠ v : ℂ × ℂ × ℂ in 𝓝 (M, r, w), ∀ k, ∀ a ∈ Set.Icc (0 : ℝ) (1 / 4),
      1 + a * sideC v.1 v.2.1 v.2.2 k ^ 2 ∈ slitPlane := by
    refine eventually_all.2 fun k ↦ ?_
    have c := (differentiable_sideC k).continuous
    exact eventually_forall_mem_compact (X := ℂ × ℂ × ℂ) (x₀ := (M, r, w))
      (D := fun v (a : ℝ) ↦ 1 + a * sideC v.1 v.2.1 v.2.2 k ^ 2) isCompact_Icc isOpen_slitPlane
      (by fun_prop) (h.side k)
  have e₂ : ∀ᶠ v : ℂ × ℂ × ℂ in 𝓝 (M, r, w), longRatio v.2.1 v.2.2 ≠ 0 :=
    continuous_longRatio.continuousAt.eventually_ne h.long
  have e₃ : ∀ᶠ v : ℂ × ℂ × ℂ in 𝓝 (M, r, w), ∀ σ : Perm (Fin 3), AngleRegular
      (decay (sideC v.1 v.2.1 v.2.2 (σ 0)) * decay (sideC v.1 v.2.1 v.2.2 (σ 1)))
      (cosineC v.2.1 v.2.2 (σ 2)) := by
    refine eventually_all.2 fun σ ↦ ?_
    have c := ((h.decay_side (σ 0)).mul (h.decay_side (σ 1))).continuousAt.prodMk
      (differentiableAt_cosineC h.long (σ 2) M).continuousAt
    refine c.eventually (p := fun p : ℂ × ℂ ↦ AngleRegular p.1 p.2) ?_
    exact eventually_forall_mem_compact (X := ℂ × ℂ) (S := {0}ᶜ) (K := Set.Icc (0 : ℝ) 1)
      (D := fun p (v : ℝ) ↦ 1 - 2 * p.2 * p.1 * v + p.1 ^ 2 * (v : ℂ) ^ 2)
      isCompact_Icc isOpen_compl_singleton (by fun_prop) (h.angle σ)
  have e₄ : ∀ᶠ v : ℂ × ℂ × ℂ in 𝓝 (M, r, w), ∀ σ : Perm (Fin 3), LoopRegular
      (sideC v.1 v.2.1 v.2.2 (σ 0) ^ 2) (sideC v.1 v.2.1 v.2.2 (σ 1) ^ 2)
      (sideC v.1 v.2.1 v.2.2 (σ 2) ^ 2) := by
    refine eventually_all.2 fun σ ↦ ?_
    have c : ∀ k, ContinuousAt (fun v : ℂ × ℂ × ℂ ↦ sideC v.1 v.2.1 v.2.2 k ^ 2) (M, r, w) :=
      fun k ↦ ((differentiable_sideC k).continuous.pow 2).continuousAt
    exact ((c (σ 0)).prodMk ((c (σ 1)).prodMk (c (σ 2)))).eventually (h.loop σ).eventually
  filter_upwards [e₁, e₂, e₃, e₄] with v h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩

/-! ### Holomorphy -/

theorem Poly.differentiableAt_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B z ω t : E → ℂ} {x : E} (hA : DifferentiableAt ℂ A x) (hB : DifferentiableAt ℂ B x)
    (hz : DifferentiableAt ℂ z x) (hω : DifferentiableAt ℂ ω x) (ht : DifferentiableAt ℂ t x)
    (p : Poly) : DifferentiableAt ℂ (fun y ↦ p.eval (A y) (B y) (z y) (ω y) (t y)) x := by
  induction p with
  | const n => exact differentiableAt_const _
  | shrinkA => exact hA
  | shrinkB => exact hB
  | restA => exact hA.const_sub 1
  | restB => exact hB.const_sub 1
  | prod => exact hz
  | rem => exact hω
  | cosine => exact ht
  | add p q hp hq => exact hp.add hq
  | sub p q hp hq => exact hp.sub hq
  | mul p q hp hq => exact hp.mul hq
  | pow p n hp => exact hp.pow n
  | neg p hp => exact hp.neg

theorem differentiableAt_sum_map {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (l : List ι) {f : ι → E → ℂ} {x : E} (h : ∀ a ∈ l, DifferentiableAt ℂ (f a) x) :
    DifferentiableAt ℂ (fun y ↦ (l.map fun a ↦ f a y).sum) x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb ↦ h b (by simp [hb]))

theorem Regular.electron (h : Regular M r w) (σ : Perm (Fin 3)) (i : Fin 12) :
    DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ electronC v.1 v.2.1 v.2.2 σ i) (M, r, w) := by
  unfold electronC
  have d₀ := h.decay_side (σ 0)
  have d₁ := h.decay_side (σ 1)
  have A := (d₀.pow 2).const_sub 1
  have B := (d₁.pow 2).const_sub 1
  have z := d₀.mul d₁
  have t := differentiableAt_cosineC h.long (σ 2) M
  have ω := DifferentiableAt.comp (M, r, w)
    (g := fun p : ℂ × ℂ × ℂ ↦ angleRemainder p.1 p.2.1 p.2.2)
    (differentiableAt_angleRemainder (h.angle σ)) ((A.mul B).prodMk (z.prodMk t))
  have L : DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ longRatio v.2.1 v.2.2) (M, r, w) := by
    unfold longRatio
    fun_prop
  refine differentiableAt_sum_map _ fun a _ ↦ ?_
  refine DifferentiableAt.mul (Poly.differentiableAt_eval A B z ω t a.c) ?_
  unfold lengthFactor
  exact DifferentiableAt.mul (by fun_prop) (L.zpow (Or.inl h.long))

theorem Regular.photon (h : Regular M r w) :
    DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ photonSumC v.1 v.2.1 v.2.2) (M, r, w) := by
  unfold photonSumC
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  exact DifferentiableAt.comp (M, r, w) (g := photonC) (differentiableAt_photonC (h.side k))
    ((differentiable_sideC k _).pow 2)

theorem Regular.loopOrder (h : Regular M r w) (σ : Perm (Fin 3)) (i : Fin 12) :
    DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ loopOrderC v.1 v.2.1 v.2.2 σ i) (M, r, w) := by
  have c : ∀ k, DifferentiableAt ℂ (fun v : ℂ × ℂ × ℂ ↦ sideC v.1 v.2.1 v.2.2 k ^ 2) (M, r, w) :=
    fun k ↦ (differentiable_sideC k _).pow 2
  have k := DifferentiableAt.comp (M, r, w)
    (g := fun s : ℂ × ℂ × ℂ ↦ loopFunC s.1 s.2.1 s.2.2 i)
    (f := fun v : ℂ × ℂ × ℂ ↦ (sideC v.1 v.2.1 v.2.2 (σ 0) ^ 2, sideC v.1 v.2.1 v.2.2 (σ 1) ^ 2,
      sideC v.1 v.2.1 v.2.2 (σ 2) ^ 2))
    (differentiableAt_loopFunC (h.loop σ) i) ((c (σ 0)).prodMk ((c (σ 1)).prodMk (c (σ 2))))
  unfold loopOrderC
  exact k

/-- **The integrand is holomorphic in all variables together** at every regular point. -/
theorem differentiableAt_weightedC (h : Regular M r w) (s : ℂ) :
    DifferentiableAt ℂ (fun v : (ℂ × ℂ × ℂ) × ℂ ↦ weightedC v.1.1 v.1.2.1 v.1.2.2 v.2)
      ((M, r, w), s) := by
  have sub : ∀ {g : ℂ × ℂ × ℂ → ℂ}, DifferentiableAt ℂ g (M, r, w) →
      DifferentiableAt ℂ (fun v : (ℂ × ℂ × ℂ) × ℂ ↦ g v.1) ((M, r, w), s) := fun {g} hg ↦
    DifferentiableAt.comp ((M, r, w), s) (g := g) hg differentiableAt_fst
  unfold weightedC
  refine DifferentiableAt.mul (DifferentiableAt.mul (by fun_prop) ?_) (sub h.photon)
  refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.fun_sum fun i _ ↦ ?_
  exact DifferentiableAt.mul (DifferentiableAt.mul (by fun_prop) (sub (h.electron σ i)))
    (sub (h.loopOrder σ i))

end QED.FourLoop.SetFourA.Num.Bound
