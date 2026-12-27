/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Error bounds for approximate solutions of linear systems of differential equations

`X` solves a linear system of `n` differential equations and `P` solves it up to a small residual.
The difference is bounded in a weighted maximum norm on a regular interval, forward and backward,
and up to a singular end point `t = 0` where the matrix is `N / t + M t`. At the singular end point
the diagonal entries of `N` enter with their sign.
-/

@[expose] public section

open Real Set Filter Topology Finset
namespace QED.Quadrature.LinearSystem
variable {n : ℕ} {w : Fin n → ℝ}

/-- One step of the weighted maximum norm along a linear system. -/
theorem slope_bound {y : ℝ → Fin n → ℝ} {y' : Fin n → ℝ} {K : Fin n → Fin n → ℝ} {r : Fin n → ℝ}
    {a b x κ δ : ℝ} (hw : ∀ i, 0 < w i) (hx : x ∈ Ico a b) [Nonempty (Fin n)]
    (hy : HasDerivWithinAt y y' (Icc a b) x)
    (he : ∀ i, w i * y' i = ∑ j, K i j * (w j * y x j) + r i)
    (hK : ∀ i, K i i * w i + ∑ j ∈ univ.erase i, |K i j| * w j ≤ κ * w i)
    (hr : ∀ i, |r i| ≤ w i * δ) {c : ℝ} (hc : κ * ‖y x‖ + δ < c) :
    ∀ᶠ z in 𝓝[>] x, slope (fun z => ‖y z‖) x z < c := by
  set η := (c - (κ * ‖y x‖ + δ)) / 2 with hη
  have hη0 : 0 < η := by linarith
  have h₁ : ∀ᶠ z in 𝓝[>] x, ‖y z - y x - (z - x) • y'‖ ≤ η * ‖z - x‖ :=
    nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem hx) (hy.isLittleO.def hη0)
  have h₂ : ∀ᶠ z in 𝓝[>] x, ∀ i, 0 < 1 + (z - x) * K i i := by
    refine eventually_all.mpr fun i => nhdsWithin_le_nhds ?_
    have : Continuous fun z : ℝ => 1 + (z - x) * K i i := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with z hz hd hxz
  have hs : 0 < z - x := sub_pos.mpr hxz
  have h₃ : ‖y x + (z - x) • y'‖ ≤ ‖y x‖ + (z - x) * (κ * ‖y x‖ + δ) := by
    refine (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
    have hwi := hw i
    have hyj (j : Fin n) : |y x j| ≤ ‖y x‖ := norm_le_pi_norm (y x) j
    have hsum : |∑ j ∈ univ.erase i, K i j * (w j * y x j)| ≤
        (∑ j ∈ univ.erase i, |K i j| * w j) * ‖y x‖ := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul, abs_of_pos (hw j), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hyj j) (by have := hw j; positivity)
    have e : w i * (y x i + (z - x) * y' i) = (1 + (z - x) * K i i) * (w i * y x i) +
        (z - x) * (∑ j ∈ univ.erase i, K i j * (w j * y x j) + r i) := by
      have := he i
      rw [← add_sum_erase _ _ (mem_univ i)] at this
      linear_combination (z - x) * this
    have h₄ : |w i * (y x i + (z - x) * y' i)| ≤ (1 + (z - x) * K i i) * (w i * ‖y x‖) +
        (z - x) * ((∑ j ∈ univ.erase i, |K i j| * w j) * ‖y x‖ + w i * δ) := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos (hd i), abs_of_pos hwi]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hyj i) hwi.le) (hd i).le
      · rw [abs_mul, abs_of_pos hs]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hsum (hr i))) hs.le
    have h₅ := mul_le_mul_of_nonneg_right (hK i) (norm_nonneg (y x))
    have h₆ := mul_le_mul_of_nonneg_left h₅ hs.le
    rw [abs_mul, abs_of_pos hwi] at h₄
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_eq_abs]
    refine le_of_mul_le_mul_left ?_ hwi
    linarith
  have h₇ : ‖y z‖ ≤ ‖y x + (z - x) • y'‖ + η * (z - x) := by
    rw [norm_of_nonneg hs.le] at hz
    have : y z = (y x + (z - x) • y') + (y z - y x - (z - x) • y') := by abel
    calc ‖y z‖ = ‖(y x + (z - x) • y') + (y z - y x - (z - x) • y')‖ := by rw [← this]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  rw [slope_def_field, div_lt_iff₀ hs]
  have : (κ * ‖y x‖ + δ + η) * (z - x) < c * (z - x) :=
    mul_lt_mul_of_pos_right (by linarith) hs
  linarith

/-- Comparison of a linear system with a scalar majorant `B`, forward in `t`. -/
theorem forward {D : ℝ → Fin n → ℝ} {K : ℝ → Fin n → Fin n → ℝ} {r : ℝ → Fin n → ℝ}
    {κ δ B B' : ℝ → ℝ} {a b k : ℝ} (hw : ∀ i, 0 < w i)
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (fun i => ∑ j, K t i j * D t j + r t i) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, ∀ i,
      K t i i * w i + ∑ j ∈ univ.erase i, |K t i j| * w j ≤ κ t * w i)
    (hr : ∀ t ∈ Icc a b, ∀ i, |r t i| ≤ w i * δ t) (hκ : ∀ t ∈ Icc a b, κ t ≤ k)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (B' t) t) (hB' : ∀ t ∈ Icc a b, κ t * B t + δ t ≤ B' t)
    (h₀ : ∀ i, |D a i| ≤ w i * B a) :
    ∀ t ∈ Icc a b, ∀ i, |D t i| ≤ w i * B t := by
  intro t ht i
  have : Nonempty (Fin n) := ⟨i⟩
  set y : ℝ → Fin n → ℝ := fun t j => D t j / w j with hy
  have hwy (t : ℝ) (j : Fin n) : w j * y t j = D t j := mul_div_cancel₀ _ (hw j).ne'
  have hy' (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt y
      (fun i => (∑ j, K x i j * D x j + r x i) / w i) (Icc a b) x :=
    hasDerivWithinAt_pi.mpr fun j => (hasDerivWithinAt_pi.mp (hD x hx) j).div_const _
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle : ∀ ε > 0, ‖y t‖ ≤ B t + ε * ((t - a + 1) * exp (k * (t - a))) := by
    intro ε hε
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := fun t => ‖y t‖)
      (f' := fun x => κ x * ‖y x‖ + δ x)
      (B := fun t => B t + ε * ((t - a + 1) * exp (k * (t - a))))
      (B' := fun t => B' t + ε * (exp (k * (t - a)) + (t - a + 1) * (exp (k * (t - a)) * k)))
      (fun x hx => (hy' x hx).continuousWithinAt.norm) ?_ ?_ ?_ ?_ ?_ ht
    · intro x hx c hc
      have hx' := Ico_subset_Icc_self hx
      refine (slope_bound hw hx (hy' x hx') (K := K x) (r := r x) (fun j => ?_) (hK x hx')
        (hr x hx') hc).frequently
      simp only [hwy]
      exact mul_div_cancel₀ _ (hw j).ne'
    · refine (pi_norm_le_iff_of_nonempty _).mpr fun j => ?_
      have : |y a j| ≤ B a := by
        rw [hy]
        simp only [abs_div, abs_of_pos (hw j)]
        rw [div_le_iff₀ (hw j), mul_comm]
        exact h₀ j
      simp only [norm_eq_abs, sub_self, mul_zero, exp_zero]
      linarith
    · exact fun x hx => ((hB x hx).continuousAt.add (by fun_prop)).continuousWithinAt
    · intro x hx
      have h₁ : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
      have h₂ := (h₁.add_const 1).mul (h₁.const_mul k).exp
      have h₃ := (hB x (Ico_subset_Icc_self hx)).add (h₂.const_mul ε)
      refine (h₃.congr_deriv ?_).hasDerivWithinAt
      ring
    · intro x hx hf
      have hx' := Ico_subset_Icc_self hx
      rw [hf]
      have h₁ := hB' x hx'
      have h₂ : 0 < ε * exp (k * (x - a)) := by positivity
      have h₃ : 0 ≤ ε * ((x - a + 1) * exp (k * (x - a))) := by
        have := sub_nonneg.mpr hx.1
        positivity
      have h₄ := mul_le_mul_of_nonneg_right (hκ x hx') h₃
      linarith
  have hlim : ‖y t‖ ≤ B t := by
    have hq : 0 < (t - a + 1) * exp (k * (t - a)) := by
      have := sub_nonneg.mpr ht.1
      positivity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hle (ε / ((t - a + 1) * exp (k * (t - a)))) (by positivity)
    rwa [div_mul_cancel₀ _ hq.ne'] at this
  rw [← hwy t i, abs_mul, abs_of_pos (hw i)]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (y t) i).trans hlim) (hw i).le

/-- Comparison of a linear system with a scalar majorant `B`, backward in `t`. -/
theorem backward {D : ℝ → Fin n → ℝ} {K : ℝ → Fin n → Fin n → ℝ} {r : ℝ → Fin n → ℝ}
    {κ δ B B' : ℝ → ℝ} {a b k : ℝ} (hw : ∀ i, 0 < w i)
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (fun i => ∑ j, K t i j * D t j + r t i) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, ∀ i,
      -K t i i * w i + ∑ j ∈ univ.erase i, |K t i j| * w j ≤ κ t * w i)
    (hr : ∀ t ∈ Icc a b, ∀ i, |r t i| ≤ w i * δ t) (hκ : ∀ t ∈ Icc a b, κ t ≤ k)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (-B' t) t) (hB' : ∀ t ∈ Icc a b, κ t * B t + δ t ≤ B' t)
    (h₀ : ∀ i, |D b i| ≤ w i * B b) :
    ∀ t ∈ Icc a b, ∀ i, |D t i| ≤ w i * B t := by
  have hm {t : ℝ} (ht : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  intro t ht i
  have := forward (D := fun t => D (-t)) (K := fun t i j => -K (-t) i j) (r := fun t i => -r (-t) i)
    (κ := fun t => κ (-t)) (δ := fun t => δ (-t)) (B := fun t => B (-t)) (B' := fun t => B' (-t))
    (a := -b) (b := -a) (k := k) hw (fun x hx => ?_)
    (fun x hx j => by simpa only [abs_neg] using hK (-x) (hm hx) j)
    (fun x hx j => by simpa only [abs_neg] using hr (-x) (hm hx) j) (fun x hx => hκ _ (hm hx))
    (fun x hx => ?_) (fun x hx => hB' _ (hm hx)) (by simpa only [neg_neg] using h₀)
    (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ i
  · simpa only [neg_neg] using this
  · have h := (hD (-x) (hm hx)).scomp x (hasDerivAt_neg x).hasDerivWithinAt fun z hz => hm hz
    refine h.congr_deriv ?_
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul, sum_neg_distrib]
    ring
  · have h := (hB (-x) (hm hx)).scomp x (hasDerivAt_neg x)
    refine h.congr_deriv ?_
    simp

/-- The difference of a solution and an approximate solution solves the system with the
residual as inhomogeneity. -/
theorem difference {X P : ℝ → Fin n → ℝ} {A : Fin n → Fin n → ℝ} {f p : Fin n → ℝ}
    {S T : Set ℝ} {t : ℝ} (hS : S ⊆ T)
    (hX : HasDerivWithinAt X (fun i => ∑ j, A i j * X t j + f i) T t)
    (hP : HasDerivWithinAt P p T t) :
    HasDerivWithinAt (fun t i => X t i - P t i) (fun i => ∑ j, A i j * (X t j - P t j) +
      -(p i - ∑ j, A i j * P t j - f i)) S t := by
  refine ((hX.sub hP).mono hS).congr_deriv ?_
  funext i
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
  ring

theorem rate_nonneg {M : Fin n → Fin n → ℝ} {L : ℝ} (hw : ∀ i, 0 < w i) (i : Fin n)
    (hM : ∀ i, ∑ j, |M i j| * w j ≤ L * w i) : 0 ≤ L :=
  nonneg_of_mul_nonneg_left ((sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hw j).le).trans
    (hM i)) (hw i)

theorem diagonal_le {M : Fin n → Fin n → ℝ} {L : ℝ} {i : Fin n}
    (hM : ∑ j, |M i j| * w j ≤ L * w i) (hw : ∀ i, 0 < w i) :
    M i i * w i + ∑ j ∈ univ.erase i, |M i j| * w j ≤ L * w i ∧
      -M i i * w i + ∑ j ∈ univ.erase i, |M i j| * w j ≤ L * w i := by
  rw [← add_sum_erase _ _ (mem_univ i)] at hM
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (M i i)) (hw i).le
  have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le (M i i)) (hw i).le
  exact ⟨by linarith, by linarith⟩

section Regular
variable {X P P' : ℝ → Fin n → ℝ} {M : ℝ → Fin n → Fin n → ℝ} {f : ℝ → Fin n → ℝ} {a b L d e : ℝ}

/-- **Regular interval, forward.** The error at the left end point and the residual control the
error of an approximate solution on the whole interval. -/
theorem regular_forward (hw : ∀ i, 0 < w i)
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (fun i => ∑ j, M t i j * X t j + f t i) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt P (P' t) (Icc a b) t)
    (hd : ∀ t ∈ Icc a b, ∀ i, |P' t i - ∑ j, M t i j * P t j - f t i| ≤ w i * d)
    (hM : ∀ t ∈ Icc a b, ∀ i, ∑ j, |M t i j| * w j ≤ L * w i)
    (he : ∀ i, |X a i - P a i| ≤ w i * e) :
    ∀ t ∈ Icc a b, ∀ i, |X t i - P t i| ≤ w i * (exp (L * (b - a)) * (e + d * (b - a))) := by
  intro t ht i
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hL := rate_nonneg hw i (hM a ha)
  have hd0 : 0 ≤ d := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hd a ha i)) (hw i)
  have he0 : 0 ≤ e := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (he i)) (hw i)
  have := forward (D := fun t i => X t i - P t i) (K := M) (κ := fun _ => L) (δ := fun _ => d)
    (B := fun t => exp (L * (t - a)) * (e + d * (t - a)))
    (B' := fun t => exp (L * (t - a)) * L * (e + d * (t - a)) + exp (L * (t - a)) * d) (k := L) hw
    (fun x hx => difference Subset.rfl (hX x hx) (hP x hx))
    (fun x hx j => (diagonal_le (hM x hx j) hw).1)
    (fun x hx j => by simpa only [abs_neg] using hd x hx j) (fun _ _ => le_rfl)
    (fun x _ => ?_) (fun x hx => ?_) (by simpa using he) t ht i
  · refine this.trans (mul_le_mul_of_nonneg_left ?_ (hw i).le)
    have h₁ : t - a ≤ b - a := by linarith [ht.2]
    have h₂ : 0 ≤ t - a := by linarith [ht.1]
    gcongr
  · have h₁ : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
    refine ((h₁.const_mul L).exp.mul ((h₁.const_mul d).const_add e)).congr_deriv ?_
    ring
  · have h₁ : 0 ≤ x - a := by linarith [hx.1]
    have h₂ := mul_le_mul_of_nonneg_right (one_le_exp (mul_nonneg hL h₁)) hd0
    linarith

/-- **Regular interval, backward.** The same with the error given at the right end point. -/
theorem regular_backward (hw : ∀ i, 0 < w i)
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (fun i => ∑ j, M t i j * X t j + f t i) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt P (P' t) (Icc a b) t)
    (hd : ∀ t ∈ Icc a b, ∀ i, |P' t i - ∑ j, M t i j * P t j - f t i| ≤ w i * d)
    (hM : ∀ t ∈ Icc a b, ∀ i, ∑ j, |M t i j| * w j ≤ L * w i)
    (he : ∀ i, |X b i - P b i| ≤ w i * e) :
    ∀ t ∈ Icc a b, ∀ i, |X t i - P t i| ≤ w i * (exp (L * (b - a)) * (e + d * (b - a))) := by
  intro t ht i
  have hb : b ∈ Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  have hL := rate_nonneg hw i (hM b hb)
  have hd0 : 0 ≤ d := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hd b hb i)) (hw i)
  have he0 : 0 ≤ e := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (he i)) (hw i)
  have := backward (D := fun t i => X t i - P t i) (K := M) (κ := fun _ => L) (δ := fun _ => d)
    (B := fun t => exp (L * (b - t)) * (e + d * (b - t)))
    (B' := fun t => exp (L * (b - t)) * L * (e + d * (b - t)) + exp (L * (b - t)) * d) (k := L) hw
    (fun x hx => difference Subset.rfl (hX x hx) (hP x hx))
    (fun x hx j => (diagonal_le (hM x hx j) hw).2)
    (fun x hx j => by simpa only [abs_neg] using hd x hx j) (fun _ _ => le_rfl)
    (fun x _ => ?_) (fun x hx => ?_) (by simpa using he) t ht i
  · refine this.trans (mul_le_mul_of_nonneg_left ?_ (hw i).le)
    have h₁ : b - t ≤ b - a := by linarith [ht.1]
    have h₂ : 0 ≤ b - t := by linarith [ht.2]
    gcongr
  · have h₁ : HasDerivAt (fun t : ℝ => b - t) (-1) x := (hasDerivAt_id x).const_sub b
    refine ((h₁.const_mul L).exp.mul ((h₁.const_mul d).const_add e)).congr_deriv ?_
    ring
  · have h₁ : 0 ≤ b - x := by linarith [hx.2]
    have h₂ := mul_le_mul_of_nonneg_right (one_le_exp (mul_nonneg hL h₁)) hd0
    linarith
end Regular

section Singular
variable {X P P' : ℝ → Fin n → ℝ} {N : Fin n → Fin n → ℝ} {M : ℝ → Fin n → Fin n → ℝ}
  {f : ℝ → Fin n → ℝ} {b h L d e m : ℝ}

/-- The row bound of `N / t + M`, with the diagonal of `N` counted with the sign `σ`. -/
theorem row_bound {A : Fin n → Fin n → ℝ} {σ t : ℝ} {i : Fin n} (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (hσ : σ = 1 ∨ σ = -1)
    (hN : σ * N i i * w i + ∑ j ∈ univ.erase i, |N i j| * w j ≤ h * w i)
    (hA : ∑ j, |A i j| * w j ≤ L * w i) :
    σ * (N i i / t + A i i) * w i + ∑ j ∈ univ.erase i, |N i j / t + A i j| * w j ≤
      (h / t + L) * w i := by
  have h₁ : ∑ j ∈ univ.erase i, |N i j / t + A i j| * w j ≤
      (∑ j ∈ univ.erase i, |N i j| * w j) / t + ∑ j ∈ univ.erase i, |A i j| * w j := by
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_right (abs_add_le (N i j / t) (A i j)) (hw j).le
    rw [abs_div, abs_of_pos ht] at this
    refine this.trans (le_of_eq ?_)
    ring
  have h₂ := div_le_div_of_nonneg_right hN ht.le
  have h₃ : σ * A i i * w i + ∑ j ∈ univ.erase i, |A i j| * w j ≤ L * w i := by
    rcases hσ with rfl | rfl
    · simpa using (diagonal_le hA hw).1
    · simpa using (diagonal_le hA hw).2
  have e₁ : (σ * N i i * w i + ∑ j ∈ univ.erase i, |N i j| * w j) / t =
      σ * (N i i / t) * w i + (∑ j ∈ univ.erase i, |N i j| * w j) / t := by ring
  have e₂ : (h / t + L) * w i = h * w i / t + L * w i := by ring
  rw [e₁] at h₂
  rw [e₂]
  linarith

theorem rate_le {t₀ t : ℝ} (h₀ : 0 < t₀) (ht : t₀ ≤ t) : h / t + L ≤ |h| / t₀ + L := by
  have : h / t ≤ |h| / t₀ :=
    div_le_div₀ (abs_nonneg h) (le_abs_self h) h₀ ht
  linarith

/-- **Singular end point, into it.** The error is given at `b` and grows at most like
`(b / t) ^ h` towards `t = 0`. -/
theorem singular_into (hw : ∀ i, 0 < w i)
    (hX : ∀ t ∈ Ioc 0 b,
      HasDerivWithinAt X (fun i => ∑ j, (N i j / t + M t i j) * X t j + f t i) (Ioc 0 b) t)
    (hP : ∀ t ∈ Ioc 0 b, HasDerivWithinAt P (P' t) (Ioc 0 b) t)
    (hN : ∀ i, -N i i * w i + ∑ j ∈ univ.erase i, |N i j| * w j ≤ h * w i)
    (hM : ∀ t ∈ Ioc 0 b, ∀ i, ∑ j, |M t i j| * w j ≤ L * w i)
    (hd : ∀ t ∈ Ioc 0 b, ∀ i,
      |P' t i - ∑ j, (N i j / t + M t i j) * P t j - f t i| ≤ w i * (d * (b / t) ^ h))
    (he : ∀ i, |X b i - P b i| ≤ w i * e) :
    ∀ t ∈ Ioc 0 b, ∀ i,
      |X t i - P t i| ≤ w i * ((b / t) ^ h * (exp (L * b) * (e + d * b))) := by
  intro t ht i
  have h0 : 0 < b := ht.1.trans_le ht.2
  have hb : b ∈ Ioc 0 b := ⟨h0, le_rfl⟩
  have hs : Icc t b ⊆ Ioc 0 b := fun x hx => ⟨ht.1.trans_le hx.1, hx.2⟩
  have hL := rate_nonneg hw i (hM b hb)
  have hd0 : 0 ≤ d := by
    have := (abs_nonneg _).trans (hd b hb i)
    rw [div_self h0.ne', one_rpow, mul_one] at this
    exact nonneg_of_mul_nonneg_right this (hw i)
  have he0 : 0 ≤ e := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (he i)) (hw i)
  have := backward (D := fun t i => X t i - P t i) (K := fun t i j => N i j / t + M t i j)
    (κ := fun t => h / t + L) (δ := fun t => d * (b / t) ^ h)
    (B := fun t => (b / t) ^ h * (exp (L * (b - t)) * (e + d * (b - t))))
    (B' := fun t => (h / t + L) * ((b / t) ^ h * (exp (L * (b - t)) * (e + d * (b - t)))) +
      (b / t) ^ h * (exp (L * (b - t)) * d)) (k := |h| / t + L) hw
    (fun x hx => difference hs (hX x (hs hx)) (hP x (hs hx)))
    (fun x hx j => ?_)
    (fun x hx j => by simpa only [abs_neg] using hd x (hs hx) j)
    (fun x hx => rate_le ht.1 hx.1)
    (fun x hx => ?_) (fun x hx => ?_) (by simpa [div_self h0.ne'] using he) t ⟨le_rfl, ht.2⟩ i
  · refine this.trans (mul_le_mul_of_nonneg_left ?_ (hw i).le)
    have h₁ : b - t ≤ b := by linarith [ht.1]
    have h₂ : 0 ≤ b - t := by linarith [ht.2]
    have h₃ : 0 < b / t := div_pos h0 ht.1
    gcongr
  · have := row_bound (σ := -1) (A := M x) hw (hs hx).1 (.inr rfl)
      (by simpa only [neg_one_mul] using hN j) (hM x (hs hx) j)
    simpa only [neg_one_mul] using this
  · have hx0 : 0 < x := (hs hx).1
    have hq : 0 < b / x := div_pos h0 hx0
    have h₁ : HasDerivAt (fun t : ℝ => b - t) (-1) x := (hasDerivAt_id x).const_sub b
    have h₂ : HasDerivAt (fun t : ℝ => b / t) (-b / x ^ 2) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hx0.ne').const_mul b
    have h₃ := h₂.rpow_const (p := h) (.inl hq.ne')
    refine (h₃.mul ((h₁.const_mul L).exp.mul ((h₁.const_mul d).const_add e))).congr_deriv ?_
    rw [rpow_sub_one hq.ne']
    simp only [Pi.mul_apply]
    field_simp
    ring
  · have h₁ : 0 ≤ b - x := by linarith [hx.2]
    have hq : 0 < b / x := div_pos h0 (hs hx).1
    have h₂ := mul_le_mul_of_nonneg_right (one_le_exp (mul_nonneg hL h₁)) hd0
    have h₃ := mul_le_mul_of_nonneg_left h₂ (rpow_pos_of_pos hq h).le
    linarith

/-- **Singular end point, out of it.** If the difference vanishes like `t ^ m` with an exponent
`m` above all growth rates of the system, it is controlled by the residual alone. -/
theorem singular_out (hw : ∀ i, 0 < w i)
    (hX : ∀ t ∈ Ioc 0 b,
      HasDerivWithinAt X (fun i => ∑ j, (N i j / t + M t i j) * X t j + f t i) (Ioc 0 b) t)
    (hP : ∀ t ∈ Ioc 0 b, HasDerivWithinAt P (P' t) (Ioc 0 b) t)
    (hN : ∀ i, N i i * w i + ∑ j ∈ univ.erase i, |N i j| * w j ≤ h * w i)
    (hM : ∀ t ∈ Ioc 0 b, ∀ i, ∑ j, |M t i j| * w j ≤ L * w i) (hm : h < m)
    (hC : ∃ C, ∀ t ∈ Ioc 0 b, ∀ i, |X t i - P t i| ≤ C * t ^ m)
    (hd : ∀ t ∈ Ioc 0 b, ∀ i,
      |P' t i - ∑ j, (N i j / t + M t i j) * P t j - f t i| ≤ w i * (d * t ^ (m - 1))) :
    ∀ t ∈ Ioc 0 b, ∀ i, |X t i - P t i| ≤ w i * (exp (L * t) * d * t ^ m / (m - h)) := by
  intro t ht i
  obtain ⟨C, hC⟩ := hC
  have hmh : 0 < m - h := sub_pos.mpr hm
  have hL := rate_nonneg hw i (hM t ht)
  have hd0 : 0 ≤ d := by
    have := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hd t ht i)) (hw i)
    exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos ht.1 _)
  -- the constant of the a priori bound, relative to the weights
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 ≤ c ∧ ∀ j, C ≤ w j * c := by
    refine ⟨∑ j, |C| / w j, sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hw j).le, fun j => ?_⟩
    have := single_le_sum (f := fun j => |C| / w j)
      (fun j _ => div_nonneg (abs_nonneg _) (hw j).le) (mem_univ j)
    calc C ≤ |C| := le_abs_self C
      _ = w j * (|C| / w j) := (mul_div_cancel₀ _ (hw j).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this (hw j).le
  have key : ∀ ε ∈ Ioc 0 t, |X t i - P t i| ≤
      w i * (exp (L * t) * (c * ε ^ (m - h) * t ^ h + d * t ^ m / (m - h))) := by
    intro ε hε
    have hs : Icc ε t ⊆ Ioc 0 b := fun x hx => ⟨hε.1.trans_le hx.1, hx.2.trans ht.2⟩
    refine forward (D := fun t i => X t i - P t i) (K := fun t i j => N i j / t + M t i j)
      (κ := fun t => h / t + L) (δ := fun t => d * t ^ (m - 1))
      (B := fun t => exp (L * t) * (c * ε ^ (m - h) * t ^ h + d * t ^ m / (m - h)))
      (B' := fun t => (h / t + L) *
        (exp (L * t) * (c * ε ^ (m - h) * t ^ h + d * t ^ m / (m - h))) +
          exp (L * t) * (d * t ^ (m - 1))) (k := |h| / ε + L) hw
      (fun x hx => difference hs (hX x (hs hx)) (hP x (hs hx)))
      (fun x hx j => ?_)
      (fun x hx j => by simpa only [abs_neg] using hd x (hs hx) j)
      (fun x hx => rate_le hε.1 hx.1)
      (fun x hx => ?_) (fun x hx => ?_) (fun j => ?_) t ⟨hε.2, le_rfl⟩ i
    · have := row_bound (σ := 1) (A := M x) hw (hs hx).1 (.inl rfl)
        (by simpa only [one_mul] using hN j) (hM x (hs hx) j)
      simpa only [one_mul] using this
    · have hx0 : 0 < x := (hs hx).1
      have h₁ := ((hasDerivAt_id x).const_mul L).exp
      have h₂ := (hasDerivAt_rpow_const (p := h) (.inl hx0.ne')).const_mul (c * ε ^ (m - h))
      have h₃ := ((hasDerivAt_rpow_const (p := m) (.inl hx0.ne')).const_mul d).div_const (m - h)
      refine (h₁.mul (h₂.add h₃)).congr_deriv ?_
      rw [rpow_sub_one hx0.ne', rpow_sub_one hx0.ne']
      simp only [Pi.add_apply, id_eq]
      field_simp
      ring
    · have hx0 : 0 < x := (hs hx).1
      have h₂ := mul_le_mul_of_nonneg_right (one_le_exp (mul_nonneg hL hx0.le))
        (mul_nonneg hd0 (rpow_pos_of_pos hx0 (m - 1)).le)
      linarith
    · have hε0 := hε.1
      have h₁ : ε ^ (m - h) * ε ^ h = ε ^ m := by rw [← rpow_add hε0]; congr 1; ring
      have h₂ : |X ε j - P ε j| ≤ w j * c * ε ^ m :=
        (hC ε (hs ⟨le_rfl, hε.2⟩) j).trans
          (mul_le_mul_of_nonneg_right (hc j) (rpow_pos_of_pos hε0 m).le)
      have h₃ : c * ε ^ m ≤ exp (L * ε) * (c * ε ^ (m - h) * ε ^ h + d * ε ^ m / (m - h)) := by
        rw [mul_assoc c, h₁]
        have h₄ : 0 ≤ d * ε ^ m / (m - h) := by positivity
        have h₅ : 0 ≤ c * ε ^ m := by positivity
        have h₆ := one_le_exp (mul_nonneg hL hε0.le)
        nlinarith
      rw [mul_assoc] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_left h₃ (hw j).le)
  have hlim : Tendsto (fun ε : ℝ => w i *
      (exp (L * t) * (c * ε ^ (m - h) * t ^ h + d * t ^ m / (m - h)))) (𝓝[>] 0)
      (𝓝 (w i * (exp (L * t) * (c * 0 * t ^ h + d * t ^ m / (m - h))))) := by
    have h₁ : Tendsto (fun ε : ℝ => ε ^ (m - h)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuousAt_rpow_const (0 : ℝ) (m - h) (.inr hmh.le)).tendsto
      rw [zero_rpow hmh.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ((((h₁.const_mul c).mul_const _).add_const _).const_mul _).const_mul _
  have := ge_of_tendsto hlim (eventually_of_mem (Ioc_mem_nhdsGT ht.1) key)
  refine this.trans (le_of_eq ?_)
  ring
end Singular
end QED.Quadrature.LinearSystem
end
