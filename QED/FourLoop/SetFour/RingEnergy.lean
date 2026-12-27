/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingPhoton
public import Mathlib.Analysis.Asymptotics.Lemmas
import QED.ChainProof.HCLimitBounds
import QED.Integration.LoopBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The light-by-light diagrams for large energies

The spatial loop momenta and `ε > 0` are fixed. Then an electron line with the momentum `q` is
bounded by a multiple of `(1 + ‖q‖)⁻¹` and a regulated photon line by a multiple of
`(1 + ‖q‖)⁻⁴` (`Tame.electron`, `Tame.photon`). `Tame f g` says that `f` is continuous and bounded by
a multiple of `g`. The open line of a light-by-light diagram is bounded (`tame_open`), and the closed
loop decays like the inverse square of its own loop momentum (`tame_ring`).
-/

@[expose] public section

open QED.WickModel QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Ends Linear basis realize light)
open QED.ChainPilot.Marked (openNode)
open QED.OrderNine QED.TwoLoop QED.OneLoop
open Complex Filter Topology Asymptotics

namespace QED.FourLoop.Ring

variable {X : Type*} [TopologicalSpace X]

/-- The function `f` is continuous and at most a multiple of `g`. -/
structure Tame (f : X → ℂ) (g : X → ℝ) : Prop where
  continuous : Continuous f
  bound : f =O[⊤] g

/-- The momentum `q` depends continuously on the parameter, and its spatial part is constant. -/
structure Still (q : X → Momentum) : Prop where
  continuous : Continuous q
  spatial : ∃ u : Fin 3 → ℝ, ∀ x i, q x i.succ = u i

namespace Still

variable {q r : X → Momentum}

theorem const (u : Momentum) : Still fun _ : X => u :=
  ⟨continuous_const, fun i => u i.succ, fun _ _ => rfl⟩

theorem add (hq : Still q) (hr : Still r) : Still fun x => q x + r x := by
  obtain ⟨u, hu⟩ := hq.spatial
  obtain ⟨w, hw⟩ := hr.spatial
  exact ⟨hq.continuous.add hr.continuous, u + w, fun x i => by simp [hu, hw]⟩

theorem zsmul (hq : Still q) (n : ℤ) : Still fun x => n • q x := by
  obtain ⟨u, hu⟩ := hq.spatial
  exact ⟨hq.continuous.zsmul n, n • u, fun x i => by simp [hu]⟩

theorem neg (hq : Still q) : Still fun x => -q x := by simpa using hq.zsmul (-1)

theorem sub (hq : Still q) (hr : Still r) : Still fun x => q x - r x := by
  simpa only [sub_eq_add_neg] using hq.add hr.neg

theorem sum {ι : Type*} (s : Finset ι) {q : ι → X → Momentum} (h : ∀ i, Still (q i)) :
    Still fun x => ∑ i ∈ s, q i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem realize {l : ℕ} {k : X → Fin l → Momentum} (hk : ∀ i, Still fun x => k x i)
    (p' p : Momentum) (c : Linear l) : Still fun x => Mixed.realize p' p (k x) c :=
  (sum Finset.univ fun j => (hk j).zsmul (c (.inl j))).add (const _)

/-- The Minkowski denominators at a fixed `ε > 0`. -/
theorem denom_bound (hq : Still q) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ x, c * (1 + ‖q x‖) ^ 2 ≤ ‖denom M ε (q x)‖ := by
  obtain ⟨u, hu⟩ := hq.spatial
  obtain ⟨c, hc, h⟩ := QED.Integration.exists_mul_one_add_sq_le_norm hε 0
    (∑ i, u i ^ 2 + M ^ 2)
  refine ⟨c / (2 * (1 + ‖u‖) ^ 2), by positivity, fun x => ?_⟩
  have hd : denom M ε (q x) =
      -((q x 0 : ℂ) + (0 : ℝ)) ^ 2 + ((∑ i, u i ^ 2 + M ^ 2 : ℝ) : ℂ) - ε * I := by
    have e : Minkowski.dot (q x) (q x) = -(q x 0) ^ 2 + ∑ i, u i ^ 2 := by
      have h1 := hu x 0
      have h2 := hu x 1
      have h3 := hu x 2
      change q x 1 = _ at h1
      change q x 2 = _ at h2
      change q x 3 = _ at h3
      rw [Fin.sum_univ_three, ← h1, ← h2, ← h3]
      simp [Minkowski.dot, Minkowski.metric, Fin.sum_univ_four]
      ring
    rw [denom, e]
    push_cast
    ring
  have hn : ‖q x‖ ≤ |q x 0| + ‖u‖ := by
    have : q x = Fin.cons (q x 0) u := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact hu x i
    calc ‖q x‖ = ‖(Fin.cons (q x 0) u : Fin 4 → ℝ)‖ := by rw [← this]
      _ ≤ _ := QED.Integration.norm_finCons_le _ _
  have h1 : (1 + ‖q x‖) ^ 2 ≤ 2 * (1 + ‖u‖) ^ 2 * (1 + (q x 0) ^ 2) := by
    have h2 : 1 + ‖q x‖ ≤ (1 + ‖u‖) * (1 + |q x 0|) := by
      nlinarith [norm_nonneg u, abs_nonneg (q x 0), mul_nonneg (norm_nonneg u) (abs_nonneg (q x 0))]
    calc (1 + ‖q x‖) ^ 2 ≤ ((1 + ‖u‖) * (1 + |q x 0|)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ = (1 + ‖u‖) ^ 2 * (1 + |q x 0|) ^ 2 := mul_pow _ _ _
      _ ≤ (1 + ‖u‖) ^ 2 * (2 * (1 + (q x 0) ^ 2)) := by
          gcongr
          nlinarith [sq_abs (q x 0), sq_nonneg (|q x 0| - 1)]
      _ = _ := by ring
  rw [hd]
  refine le_trans ?_ (h (q x 0) 0 _ (by simp) le_rfl)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]

theorem inv_denom (hq : Still q) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tame (fun x => (denom M ε (q x))⁻¹) fun x => ((1 + ‖q x‖) ^ 2)⁻¹ := by
  obtain ⟨c, hc, h⟩ := hq.denom_bound M hε
  refine ⟨QED.ChainProof.HCLimit.continuous_inv_denom_comp M hε hq.continuous,
    isBigO_top.mpr ⟨c⁻¹, fun x => ?_⟩⟩
  rw [norm_inv, Real.norm_of_nonneg (by positivity), ← mul_inv]
  exact inv_anti₀ (by positivity) (h x)

end Still

namespace Tame

variable {f f' : X → ℂ} {g g' : X → ℝ} {q : X → Momentum}

theorem const (c : ℂ) : Tame (fun _ : X => c) fun _ => 1 :=
  ⟨continuous_const, isBigO_top.mpr ⟨‖c‖, by simp⟩⟩

theorem mul (h : Tame f g) (h' : Tame f' g') :
    Tame (fun x => f x * f' x) fun x => g x * g' x :=
  ⟨h.continuous.mul h'.continuous, h.bound.mul h'.bound⟩

theorem const_mul (h : Tame f g) (c : ℂ) : Tame (fun x => c * f x) g :=
  ⟨continuous_const.mul h.continuous, h.bound.const_mul_left c⟩

theorem neg (h : Tame f g) : Tame (fun x => -f x) g := ⟨h.continuous.neg, h.bound.neg_left⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → ℂ} (h : ∀ i ∈ s, Tame (f i) g) :
    Tame (fun x => ∑ i ∈ s, f i x) g :=
  ⟨continuous_finsetSum _ fun i hi => (h i hi).continuous,
    IsBigO.fun_sum fun i hi => (h i hi).bound⟩

theorem prod {ι : Type*} (s : Finset ι) {f : ι → X → ℂ} {g : ι → X → ℝ}
    (h : ∀ i ∈ s, Tame (f i) (g i)) :
    Tame (fun x => ∏ i ∈ s, f i x) fun x => ∏ i ∈ s, g i x :=
  ⟨continuous_finsetProd _ fun i hi => (h i hi).continuous,
    IsBigO.finsetProd fun i hi => (h i hi).bound⟩

theorem weaken (h : Tame f g) (c : ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, g x ≤ c * g' x) :
    Tame f g' := by
  refine ⟨h.continuous, h.bound.trans (isBigO_top.mpr ⟨|c|, fun x => ?_⟩)⟩
  rw [Real.norm_of_nonneg (hg x)]
  refine (hh x).trans ((le_abs_self _).trans_eq ?_)
  rw [abs_mul, Real.norm_eq_abs]

/-- An electron line. -/
theorem electron (hq : Still q) (M : ℝ) {ε : ℝ} (hε : 0 < ε) (a b : Id) :
    Tame (fun x => electronPropagator M ε (q x) a b) fun x => (1 + ‖q x‖)⁻¹ := by
  have hs : Tame (fun x => ((M : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Dirac.slash (q x)) a b)
      fun x => 1 + ‖q x‖ := by
    constructor
    · have h := QED.ChainProof.HCLimit.continuous_slash_comp hq.continuous
      exact ((continuous_const.sub h).matrix_elem a b)
    · refine isBigO_top.mpr ⟨‖((M : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) a b‖ +
        ∑ κ, ‖Dirac.gamma κ a b‖, fun x => ?_⟩
      rw [Real.norm_of_nonneg (by positivity), Matrix.sub_apply]
      refine (norm_sub_le _ _).trans
        ((add_le_add le_rfl (SelfEnergyLimit.norm_slash_apply_le (q x) a b)).trans ?_)
      have h1 : 0 ≤ ∑ κ, ‖Dirac.gamma κ a b‖ := by positivity
      have h2 := norm_nonneg (((M : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) a b)
      nlinarith [norm_nonneg (q x), mul_nonneg h2 (norm_nonneg (q x))]
  refine ((hq.inv_denom M hε).mul hs).weaken 1 (fun x => by positivity) fun x => ?_
  have : (0 : ℝ) < 1 + ‖q x‖ := by positivity
  rw [one_mul, sq, mul_inv, mul_assoc, inv_mul_cancel₀ this.ne', mul_one]

/-- A regulated photon line. -/
theorem photon (hq : Still q) (P : Params) (hε : 0 < P.ε) (a b : Id) :
    Tame (fun x => light P (q x) a b) fun x => ((1 + ‖q x‖) ^ 4)⁻¹ := by
  have h := (((hq.inv_denom P.mγ hε).mul (hq.inv_denom P.Λ hε)).const_mul
    (1 / I * (((Minkowski.metric a b : ℝ) : ℂ) * ((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ))))
  have e : (fun x => light P (q x) a b) = fun x => 1 / I *
      (((Minkowski.metric a b : ℝ) : ℂ) * ((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ)) *
      ((denom P.mγ P.ε (q x))⁻¹ * (denom P.Λ P.ε (q x))⁻¹) := by
    funext x
    have h1 := QED.TwoLoop.NestedVPFubiniBound.denom_ne_zero P.mγ hε (q x)
    have h2 := QED.TwoLoop.NestedVPFubiniBound.denom_ne_zero P.Λ hε (q x)
    change 1 / I * (((Minkowski.metric a b : ℝ) : ℂ) *
      ((denom P.mγ P.ε (q x))⁻¹ - (denom P.Λ P.ε (q x))⁻¹)) = _
    rw [inv_sub_inv h1 h2, show denom P.Λ P.ε (q x) - denom P.mγ P.ε (q x) =
      ((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) by unfold denom; push_cast; ring]
    rw [div_eq_mul_inv (_ : ℂ) (denom P.mγ P.ε (q x) * _), mul_inv]
    ring
  rw [e]
  refine h.weaken 1 (fun x => by positivity) fun x => ?_
  rw [one_mul, ← mul_inv, ← pow_add]

end Tame

/-! ### The light-by-light diagrams -/

variable (P : Params) (D : Ct) (i : Fin 6) (p' p : Momentum)
variable {k : X → Fin 3 → Momentum}

/-- The open line is bounded. -/
theorem tame_open (hε : 0 < P.ε) (hk : ∀ i, Still fun x => k x i) (t : Ends)
    (d : Keys (plainHost i)) :
    Tame (fun x => openChain P D (plainHost i) p' p (k x) t d) fun _ => 1 := by
  refine Tame.sum _ fun y _ => ?_
  have h₁ : Tame (fun x => ∏ j, atOpen P D (plainHost i) p' p (k x) t d y j) fun _ => 1 := by
    have h := Tame.prod Finset.univ (X := X)
      (f := fun j x => atOpen P D (plainHost i) p' p (k x) t d y j) (g := fun _ _ => 1)
      fun j _ => by fin_cases j <;> exact Tame.const _
    exact h.weaken 1 (fun _ => by simp) fun _ => by simp
  have h₂ : Tame (fun x => spine P (plainHost i) p' p (k x) y) fun _ => 1 := by
    have h := Tame.prod Finset.univ (X := X)
      (f := fun e x => (1 / I) * electronPropagator P.m P.ε
        (realize p' p (k x) ((plainHost i).electron e)) (y.2 e) (y.1 e)) (g := fun _ _ => 1)
      fun e _ => ((Tame.electron (Still.realize hk p' p _) P.m hε _ _).const_mul _).weaken 1
        (fun x => by positivity) fun x => by
          rw [one_mul]
          exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))
    exact h.weaken 1 (fun _ => by simp) fun _ => by simp
  simpa only [mul_one] using h₁.mul h₂

/-- The closed loop decays like the inverse square of its loop momentum: the two lines next to the
external photon carry this momentum up to a constant. -/
theorem tame_ring (hε : 0 < P.ε) (hk : ∀ i, Still fun x => k x i) (μ : Id)
    (d : Keys (plainHost i)) :
    Tame (fun x => ringLoop P D (plainHost i) p' p (k x) μ d) fun x => ((1 + ‖k x 2‖) ^ 2)⁻¹ := by
  refine (Tame.sum _ fun f _ => (Tame.sum _ fun y _ => ?_).const_mul _).neg
  have h₁ : Tame (fun x => ∏ j, atRing P D (plainHost i) p' p (k x) μ d f y j) fun _ => 1 := by
    have h := Tame.prod Finset.univ (X := X)
      (f := fun j x => atRing P D (plainHost i) p' p (k x) μ d f y j) (g := fun _ _ => 1)
      fun j _ => by fin_cases j <;> exact Tame.const _
    exact h.weaken 1 (fun _ => by simp) fun _ => by simp
  have h₂ := Tame.prod Finset.univ (X := X)
    (f := fun e x => (1 / I) * electronPropagator ((flavors P).mass f) P.ε
      (realize p' p (k x) ((plainHost i).ring e)) (y.2 e) (y.1 (e + 1)))
    fun e _ => (Tame.electron (Still.realize hk p' p ((plainHost i).ring e))
      ((flavors P).mass f) hε _ _).const_mul _
  refine (h₁.mul h₂).weaken (1 + ‖p' - p‖) (fun x => by positivity) fun x => ?_
  have e₀ : realize p' p (k x) ((plainHost i).ring 0) = k x 2 - (p' - p) := by
    change realize p' p (k x) (basis (.inl (2 : Fin 3)) - basis (.inr true) + basis (.inr false)) = _
    rw [map_add, map_sub, realize_loop, realize_in, realize_out]
    abel
  have e₃ : realize p' p (k x) ((plainHost i).ring 3) = k x 2 := realize_loop p' p (k x) 2
  have one (e : Fin 4) : (1 + ‖realize p' p (k x) ((plainHost i).ring e)‖)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))
  have pos (e : Fin 4) : 0 ≤ (1 + ‖realize p' p (k x) ((plainHost i).ring e)‖)⁻¹ := by positivity
  have h0 : (1 + ‖k x 2 - (p' - p)‖)⁻¹ ≤ (1 + ‖p' - p‖) * (1 + ‖k x 2‖)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have := norm_add_le (k x 2 - (p' - p)) (p' - p)
    rw [sub_add_cancel] at this
    nlinarith [mul_nonneg (norm_nonneg (k x 2 - (p' - p))) (norm_nonneg (p' - p))]
  change 1 * ∏ e : Fin 4, (1 + ‖realize p' p (k x) ((plainHost i).ring e)‖)⁻¹ ≤ _
  rw [one_mul, Fin.prod_univ_four]
  calc _ ≤ ((1 + ‖p' - p‖) * (1 + ‖k x 2‖)⁻¹) * 1 * 1 * (1 + ‖k x 2‖)⁻¹ := by
        refine mul_le_mul (mul_le_mul (mul_le_mul ?_ (one 1) (pos 1) (by positivity)) (one 2)
          (pos 2) (by positivity)) (by rw [e₃]) (pos 3) (by positivity)
        rw [e₀]
        exact h0
    _ = _ := by rw [sq, mul_inv]; ring

end QED.FourLoop.Ring

end
