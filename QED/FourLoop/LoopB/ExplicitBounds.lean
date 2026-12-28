/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.ExplicitLabel
public import QED.FourLoop.LoopB.Relations

/-!
# Explicit bounds for labels of the eight families

`x` is the square of the mass in the closed loop. For a label that passes the check `boundOk`, for
`x ≥ 1` and irrational `d` near `4`:

* `exists_series_of_boundOk`: **the value is a power series in `d - 4`** with explicit bounds for
  its coefficients;
* `eventually_abs_re_le`: the bound `B x ^ (-pw)` for the value;
* `eventually_abs_re_sub_le`: the bound for the difference of the values in two dimensions;
* `limit_anti`: **the limits at the dimension `4` are nonnegative and decrease** in `x`;
* `limit_le_of_sum_le`: bounds for all `x ≥ 1` from one weighted sum at `x = 1`.
-/

@[expose] public section

open Filter Topology QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.LoopB.Families

/-- The check of a certificate for a label of one of the eight families. The dimensions are between
`4 - 2 q / Dd` and `4 + 2 q / Dd`. -/
def boundOk (q Dd : ℕ) (e : LabCert) : Bool :=
  Nat.blt (e.key / 16 ^ 14) 8 && (Nat.blt 0 q && (Nat.ble q Dd &&
    labOk prob 14 (e.key / 16 ^ 14) q Dd e))

variable {q Dd : ℕ} {e : LabCert}

/-- The half of the length of the interval of dimensions. -/
noncomputable def rad (q Dd : ℕ) : ℝ := 2 * q / Dd

theorem rad_pos (h : boundOk q Dd e = true) : 0 < rad q Dd := by
  simp only [boundOk, Bool.and_eq_true] at h
  have h1 : 0 < q := Nat.le_of_ble_eq_true h.2.1
  have h2 : 0 < Dd := h1.trans_le (Nat.le_of_ble_eq_true h.2.2.1)
  unfold rad
  positivity

/-- The value as a function with a bound for its power series. -/
theorem exists_serLe_of_boundOk (h : boundOk q Dd e = true) {x : ℝ} (hx : 1 ≤ x) :
    ∃ F : ℝ → ℝ, SerLe (rad q Dd) F (e.B * x ^ (-(e.pw : ℤ))) ∧
      ∀ d : ℝ, |d - 4| ≤ rad q Dd → Irr d → prob.packVal 14 d x e.key = F (d - 4) := by
  simp only [boundOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : e.key / 16 ^ 14 < 8 := Nat.le_of_ble_eq_true h1
  have h2' : 0 < q := Nat.le_of_ble_eq_true h2
  have h3' : q ≤ Dd := Nat.le_of_ble_eq_true h3
  obtain ⟨F, hF, hv⟩ := (shell ⟨_, h1'⟩).serLe_packVal (by norm_num) (card_eq ⟨_, h1'⟩)
    (h2'.trans_le h3') (by omega) h4 hx
  refine ⟨F, ?_, fun d hd hdI => hv d hd hdI ?_⟩
  · rw [← Real.rpow_intCast]
    push_cast
    exact hF
  · have h5 : (q : ℝ) / Dd ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h3') (Nat.cast_nonneg _)
    have h6 : rad q Dd = 2 * (q / Dd) := mul_div_assoc _ _ _
    linarith [(abs_le.1 hd).1]

/-- **The value of a label as a power series in `d - 4`**, with bounds for the coefficients. -/
theorem exists_series_of_boundOk (h : boundOk q Dd e = true) {x : ℝ} (hx : 1 ≤ x) :
    ∃ f : ℕ → ℝ, (∀ i, |f i| ≤ e.B * x ^ (-(e.pw : ℤ)) / rad q Dd ^ i) ∧
      (∀ s : Finset ℕ, ∑ i ∈ s, |f i| * rad q Dd ^ i ≤ e.B * x ^ (-(e.pw : ℤ))) ∧
        ∀ d : ℝ, |d - 4| ≤ rad q Dd → Irr d →
          HasSum (fun i => f i * (d - 4) ^ i) (prob.packVal 14 d x e.key).re := by
  obtain ⟨F, hF, hv⟩ := exists_serLe_of_boundOk h hx
  obtain ⟨f, h1, h2, h3⟩ := hF.exists_coeff (rad_pos h)
  refine ⟨f, h1, h2, fun d hd hdI => ?_⟩
  rw [hv d hd hdI, Complex.ofReal_re]
  exact h3 _ hd

theorem abs_re_le (h : boundOk q Dd e = true) {x : ℝ} (hx : 1 ≤ x) {d : ℝ}
    (hd : |d - 4| ≤ rad q Dd) (hdI : Irr d) :
    |(prob.packVal 14 d x e.key).re| ≤ e.B * x ^ (-(e.pw : ℤ)) := by
  obtain ⟨F, hF, hv⟩ := exists_serLe_of_boundOk h hx
  rw [hv d hd hdI, Complex.ofReal_re]
  exact hF.le hd

theorem abs_re_sub_le (h : boundOk q Dd e = true) {x : ℝ} (hx : 1 ≤ x) {d d' : ℝ}
    (hd : |d - 4| ≤ rad q Dd / 2) (hdI : Irr d) (hd' : |d' - 4| ≤ rad q Dd / 2) (hdI' : Irr d') :
    |(prob.packVal 14 d x e.key).re - (prob.packVal 14 d' x e.key).re| ≤
      e.B / rad q Dd * |d - d'| * x ^ (-(e.pw : ℤ)) := by
  obtain ⟨F, hF, hv⟩ := exists_serLe_of_boundOk h hx
  have hr := rad_pos h
  rw [hv d (hd.trans (by linarith)) hdI, hv d' (hd'.trans (by linarith)) hdI', Complex.ofReal_re,
    Complex.ofReal_re]
  refine (hF.sub_le hr hd hd').trans_eq ?_
  rw [sub_sub_sub_cancel_right]
  ring

variable {l : Filter ℝ}

theorem eventually_near (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d : ℝ in l, |d - 4| ≤ r ∧ Irr d := by
  have h1 : ∀ᶠ d : ℝ in 𝓝 4, |d - 4| ≤ r :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds (4 : ℝ) hr) fun d hd => by
      rwa [Metric.mem_closedBall, Real.dist_eq] at hd
  exact (h1.filter_mono hl).and hi

/-- **The bound for the value** near the dimension `4`. -/
theorem eventually_abs_re_le (h : boundOk q Dd e = true) (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) : ∀ᶠ d in l, ∀ x : ℝ, 1 ≤ x →
      |(prob.packVal 14 d x e.key).re| ≤ e.B * x ^ (-(e.pw : ℤ)) :=
  (eventually_near hl hi (rad_pos h)).mono fun _ hd _ hx => abs_re_le h hx hd.1 hd.2

/-- **The bound for the difference** of the values in two dimensions near `4`. -/
theorem eventually_abs_re_sub_le (h : boundOk q Dd e = true) (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) : ∀ᶠ d in l, ∀ᶠ d' in l, ∀ x : ℝ, 1 ≤ x →
      |(prob.packVal 14 d x e.key).re - (prob.packVal 14 d' x e.key).re| ≤
        e.B / rad q Dd * |d - d'| * x ^ (-(e.pw : ℤ)) := by
  have h1 := eventually_near hl hi (half_pos (rad_pos h))
  exact h1.mono fun d hd => h1.mono fun d' hd' x hx =>
    abs_re_sub_le h hx hd.1 hd.2 hd'.1 hd'.2

/-- **The value of a label without numerators is nonnegative and decreases** in `x = M²`. -/
theorem re_packVal_anti (h : boundOk q Dd e = true) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {d : ℝ}
    (hd : |d - 4| ≤ rad q Dd) (hdI : Irr d) : 0 ≤ (prob.packVal 14 d y e.key).re ∧
      (prob.packVal 14 d y e.key).re ≤ (prob.packVal 14 d x e.key).re := by
  simp only [boundOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : e.key / 16 ^ 14 < 8 := Nat.le_of_ble_eq_true h1
  have h2' : 0 < q := Nat.le_of_ble_eq_true h2
  have h3' : q ≤ Dd := Nat.le_of_ble_eq_true h3
  refine (shell ⟨_, h1'⟩).packVal_anti (by norm_num) (card_eq ⟨_, h1'⟩) (h2'.trans_le h3')
    (by omega) h4 hx hxy hd hdI ?_
  have h5 : (q : ℝ) / Dd ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h3') (Nat.cast_nonneg _)
  have h6 : rad q Dd = 2 * (q / Dd) := mul_div_assoc _ _ _
  linarith [(abs_le.1 hd).1]

/-- **The limits at the dimension `4` are nonnegative and decrease.** -/
theorem limit_anti [l.NeBot] (h : boundOk q Dd e = true) (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, 1 ≤ x → Tendsto (fun d => (prob.packVal 14 d x e.key).re) l (𝓝 (g x)))
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : 0 ≤ g y ∧ g y ≤ g x := by
  have h1 := (eventually_near hl hi (rad_pos h)).mono fun d hd =>
    re_packVal_anti h hx hxy hd.1 hd.2
  exact ⟨ge_of_tendsto (hg y (hx.trans hxy)) (h1.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (hg y (hx.trans hxy)) (hg x hx) (h1.mono fun _ h => h.2)⟩

/-- **Bounds from one number.** If a sum of limits with positive weights is at most `C` at `x = 1`,
each of them is at most `C / w` for all `x ≥ 1`. -/
theorem limit_le_of_sum_le [l.NeBot] {ι : Type*} {s : Finset ι} {e : ι → LabCert} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (h : ∀ i ∈ s, boundOk q Dd (e i) = true) (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, ∀ x : ℝ, 1 ≤ x →
      Tendsto (fun d => (prob.packVal 14 d x (e i).key).re) l (𝓝 (g i x)))
    {C : ℝ} (hC : ∑ i ∈ s, w i * g i 1 ≤ C) {i : ι} (his : i ∈ s) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ g i x ∧ g i x ≤ C / w i := by
  have h1 (j : ι) (hj : j ∈ s) := limit_anti (h j hj) hl hi (hg j hj) le_rfl hx
  refine ⟨(h1 i his).1, (h1 i his).2.trans ((le_div_iff₀' (hw i his)).2 (le_trans ?_ hC))⟩
  exact Finset.single_le_sum (f := fun j => w j * g j 1)
    (fun j hj => mul_nonneg (hw j hj).le ((h1 j hj).1.trans (h1 j hj).2)) his

end QED.FourLoop.LoopB.Families

end
