/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Iterated Schwarz lemma, and numbers that are almost in `[0, 1]`

* `iterSchwarz`: a function of several complex variables that vanishes on every hyperplane
  `z i = 0`, `i ∈ I`, is bounded by the product of the `‖z i‖ / ρ`.
* `near ρ`: the numbers that are real in `[0, 1]` or have norm at most `ρ`. They form a submonoid,
  so monomials in such numbers are again of this kind.
-/

public section

open Metric Set Filter Asymptotics Function Topology

namespace QED.ThreeLoopE.ThmR

variable {ι : Type*} [DecidableEq ι]

/-- The points of the polydisc: free variables are nonzero and small, the others are fixed. -/
@[expose] def Adm (I : Finset ι) (ρ : ℝ) (t z : ι → ℂ) : Prop :=
  (∀ i ∈ I, z i ≠ 0 ∧ ‖z i‖ < ρ) ∧ ∀ i ∉ I, z i = t i

theorem Adm.update {I : Finset ι} {ρ : ℝ} {t z : ι → ℂ} (h : Adm I ρ t z) {i : ι} (hi : i ∈ I)
    {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ < ρ) : Adm I ρ t (update z i w) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases eq_or_ne k i with rfl | e
    · simpa using ⟨h0, hw⟩
    · simpa [update_of_ne e] using h.1 k hk
  · have e : k ≠ i := by rintro rfl; exact hk hi
    simpa [update_of_ne e] using h.2 k hk

/-- **The iterated Schwarz lemma**, for vanishing of order `σ i + 1` in the variable `i`. -/
theorem iterSchwarz {f : (ι → ℂ) → ℂ} {t : ι → ℂ} {I : Finset ι} {ρ C : ℝ} (σ : ι → ℕ) (hρ : 0 < ρ)
    (hd : ∀ z, Adm I ρ t z → ∀ i ∈ I, DifferentiableOn ℂ (fun w => f (update z i w)) (ball 0 ρ))
    (h0 : ∀ z, Adm I ρ t z → ∀ i ∈ I, f (update z i 0) = 0)
    (hv : ∀ z, Adm I ρ t z → ∀ i ∈ I, (fun w => f (update z i w)) =o[𝓝 0] fun w => ‖w‖ ^ σ i)
    (hb : ∀ z, Adm I ρ t z → ‖f z‖ ≤ C) (z : ι → ℂ) (hz : Adm I ρ t z) :
    ‖f z‖ ≤ C * ∏ i ∈ I, (‖z i‖ / ρ) ^ (σ i + 1) := by
  suffices H : ∀ J ⊆ I, ∀ z, Adm I ρ t z → ‖f z‖ ≤ C * ∏ i ∈ J, (‖z i‖ / ρ) ^ (σ i + 1)
    from H I subset_rfl z hz
  intro J
  induction J using Finset.induction_on with
  | empty => intro _ z hz; simpa using hb z hz
  | insert j J hj ih =>
    intro hJ z hz
    have hjI := hJ (Finset.mem_insert_self j J)
    obtain ⟨-, hzj⟩ := hz.1 j hjI
    have hC : 0 ≤ C := (norm_nonneg _).trans (hb z hz)
    have hprod : ∀ w, ∏ i ∈ J, (‖update z j w i‖ / ρ) ^ (σ i + 1) =
        ∏ i ∈ J, (‖z i‖ / ρ) ^ (σ i + 1) := fun w =>
      Finset.prod_congr rfl fun i hi => by rw [update_of_ne (by rintro rfl; exact hj hi)]
    have hP : 0 ≤ C * ∏ i ∈ J, (‖z i‖ / ρ) ^ (σ i + 1) :=
      mul_nonneg hC (Finset.prod_nonneg fun i _ => by positivity)
    have hm : MapsTo (fun w => f (update z j w)) (ball 0 ρ)
        (closedBall (f (update z j 0)) (C * ∏ i ∈ J, (‖z i‖ / ρ) ^ (σ i + 1))) := by
      intro w hw
      rw [h0 z hz j hjI, mem_closedBall_zero_iff]
      rcases eq_or_ne w 0 with rfl | hw0
      · simpa only [h0 z hz j hjI, norm_zero] using hP
      · have := ih ((Finset.subset_insert _ _).trans hJ) _
          (hz.update hjI hw0 (mem_ball_zero_iff.1 hw))
        rwa [hprod] at this
    have key := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := σ j)
      (hd z hz j hjI) hm
      (by simpa only [h0 z hz j hjI, sub_zero] using hv z hz j hjI) (mem_ball_zero_iff.2 hzj)
    rw [h0 z hz j hjI, update_eq_self, dist_zero_right, dist_zero_right] at key
    rw [Finset.prod_insert hj]
    calc _ ≤ _ := key
      _ = _ := by ring

/-! ### Numbers that are almost in `[0, 1]` -/

/-- Real in `[0, 1]`, or of norm at most `ρ ≤ 1`. -/
@[expose] def near (ρ : ℝ) (h : ρ ≤ 1) : Submonoid ℂ where
  carrier := {w | (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = t) ∨ ‖w‖ ≤ ρ}
  one_mem' := Or.inl ⟨1, zero_le_one, le_rfl, by simp⟩
  mul_mem' := by
    have n1 : ∀ {w : ℂ}, ((∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = t) ∨ ‖w‖ ≤ ρ) → ‖w‖ ≤ 1 := by
      rintro w (⟨t, h0, h1, rfl⟩ | h2)
      · simpa [abs_of_nonneg h0] using h1
      · exact h2.trans h
    intro a b ha hb
    rcases ha with ⟨s, s0, s1, rfl⟩ | ha
    · rcases hb with ⟨t, t0, t1, rfl⟩ | hb
      · exact Or.inl ⟨s * t, by positivity, by nlinarith, by push_cast; rfl⟩
      · right
        have := n1 (Or.inl ⟨s, s0, s1, rfl⟩)
        rw [norm_mul]; nlinarith [norm_nonneg b, norm_nonneg (s : ℂ)]
    · right
      have := n1 hb
      rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]

variable {ρ : ℝ} {h : ρ ≤ 1} {w : ℂ}

theorem near_ofReal {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t : ℂ) ∈ near ρ h :=
  Or.inl ⟨t, h0, h1, rfl⟩

theorem near_small (hw : ‖w‖ ≤ ρ) : w ∈ near ρ h := Or.inr hw

theorem norm_le_of_near (hw : w ∈ near ρ h) : ‖w‖ ≤ 1 := by
  rcases hw with ⟨t, h0, h1, rfl⟩ | h2
  · simpa [abs_of_nonneg h0] using h1
  · exact h2.trans h

theorem re_of_near (h0 : 0 ≤ ρ) (hw : w ∈ near ρ h) : -ρ ≤ w.re ∧ |w.im| ≤ ρ := by
  rcases hw with ⟨t, h1, -, rfl⟩ | h2
  · simpa using ⟨by linarith, h0⟩
  · exact ⟨(abs_le.1 ((Complex.abs_re_le_norm w).trans h2)).1, (Complex.abs_im_le_norm w).trans h2⟩

/-- Nonnegative integer powers stay in the submonoid. -/
theorem near_zpow (hw : w ∈ near ρ h) {n : ℤ} (hn : 0 ≤ n) : w ^ n ∈ near ρ h := by
  lift n to ℕ using hn
  rw [zpow_natCast]; exact pow_mem hw n

end QED.ThreeLoopE.ThmR
