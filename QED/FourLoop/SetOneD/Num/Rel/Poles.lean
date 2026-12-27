/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.Good

/-!
# The orders of the poles of the masters of group I(d)

`HasOrder κ rest p`: the value of the packed label `κ`, at `s` or at rest, is `O((4 - d) ^ (-p))`,
uniformly for `s` close to each `s₀ > 0`. The orders of 38 labels follow from tables which the
kernel checks (`GaussCert.poleOk`), with the rows of the sectors in `Rel/Exist*`. Of these labels
33 converge at `d = 4`; for them the table has one entry.
-/

@[expose] public section

open Filter Topology Asymptotics QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.LineCont.FacetPole (state)

namespace QED.FourLoop.QuenchedLoop.Num.Rel

/-- The sectors at external square `0`. -/
def probRest : Prob := ⟨3, 0, 0, prob.secs⟩

theorem probRest_sq {t : ℝ} : probRest.sq t = 0 := by simp [Prob.sq, probRest]

theorem same_rest : Same probRest sectors := same_sectors

/-- **The value of a packed label has a pole of order at most `p`**, uniformly near each
`s₀ > 0`. -/
def HasOrder (κ : ℕ) (rest : Bool) (p : ℕ) : Prop :=
  ∀ s₀ : ℝ, 0 < s₀ → ∃ K, ∀ᶠ x : ℝ × ℝ in toFour ×ˢ 𝓝 s₀,
    |(⟨unpack sectors κ, rest⟩ : Point).val x.1 x.2| ≤ K * ((4 - x.1) ^ p)⁻¹

/-- The order from a table. -/
theorem hasOrder {P : Prob} (hP : Same P sectors) {rest : Bool}
    (hs : ∀ s, 0 < s → P.sq s = if rest then 0 else s) {k : ℕ} {E : List (List ℕ)}
    {U : List (List ℤ)} (h : P.FamsOn k E U) {T : List (List ℤ × ℕ × ℕ)} {κ p : ℕ}
    (hκ : Proper sectors κ) (hT : poleOk P k E U T κ p = true) : HasOrder κ rest p := by
  intro s₀ hs₀
  have hk : κ / 16 ^ 9 = k := by
    simp only [poleOk, Bool.and_eq_true, decide_eq_true_eq] at hT
    exact hT.1.1.1.1
  have hi : ∀ᶠ d : ℝ in toFour, TwoLoopSESector.Irr d := toFour_dims.mono fun d hd => irr_of_mem hd
  have h4 : toFour ≤ 𝓝 4 := nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := (h.isBigO_value hT h4 hi hs₀).bound
  have hg : ContinuousAt (fun d => (|loopGamma d ^ (unpack sectors κ).sector.loops|)⁻¹) 4 := by
    have h1 : ContinuousAt loopGamma 4 :=
      ContinuousAt.comp (f := fun d : ℝ => 3 - d / 2) (g := Real.Gamma)
        (Real.differentiableAt_Gamma fun m => by
          have : (0 : ℝ) ≤ m := m.cast_nonneg
          linarith).continuousAt (by fun_prop)
    refine (h1.pow _).abs.inv₀ (abs_ne_zero.2 (pow_ne_zero _ ?_))
    exact (Real.Gamma_pos_of_pos (by norm_num)).ne'
  obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ d in 𝓝 (4 : ℝ),
      (|loopGamma d ^ (unpack sectors κ).sector.loops|)⁻¹ < M :=
    ⟨_, hg.eventually_lt_const (lt_add_one _)⟩
  refine ⟨|C| * M, ?_⟩
  filter_upwards [hC, tendsto_fst.eventually (h4 hM), tendsto_fst.eventually toFour_dims,
    tendsto_snd.eventually (lt_mem_nhds hs₀)] with x h1 h2 h3 h5
  have h6 : 0 < 4 - x.1 := sub_pos.2 h3.2.1
  have h7 := value_eq hP hκ (t := x.2) (d := x.1) (by linarith [h3.1])
    (hk ▸ h.fams.fine (irr_of_mem h3) h5)
  have h8 : ‖(((x.1 : ℂ) - 4)⁻¹) ^ p‖ = ((4 - x.1) ^ p)⁻¹ := by
    rw [norm_pow, norm_inv, inv_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos h6]
  rw [h7, Complex.norm_real, Real.norm_eq_abs, abs_mul, h8, hs _ h5] at h1
  have h9 : (1 : ℝ) ≤ |2 ^ deg (unpack sectors κ)| := by
    rw [abs_of_pos (by positivity)]
    exact one_le_pow₀ one_le_two
  have h10 : 0 ≤ ((4 - x.1) ^ p)⁻¹ := by positivity
  have h11 := (le_mul_of_one_le_left (abs_nonneg _) h9).trans
    (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) h10))
  rw [Point.val, abs_div, div_eq_mul_inv, mul_right_comm]
  exact mul_le_mul h11 h2.le (by positivity) (by positivity)

/-- **A label that converges at `d = 4`** is bounded. -/
theorem hasOrder_zero {k : ℕ} {E : List (List ℕ)} {U : List (List ℤ)} (h : prob.FamsOn k E U)
    {κ : ℕ} (hκ : Proper sectors κ)
    (hT : poleOk prob k E U [(state U (linePow (prob.sec k).N κ) 0, 0, 0)] κ 0 = true) :
    HasOrder κ false 0 :=
  hasOrder same_sectors (fun _ _ => prob_sq) h hκ hT


/-- The sector 2 at external square `0`. -/
theorem famsRest2 : probRest.FamsOn 2 ((tab2.polyU ++ tab2.polyΦ).map Prod.fst) rows2 :=
  Prob.famsOn_of_ok (τ := tab2) (U := rows2) (w := [8, 8, 12, 12])
    (h := 11) (C := cone2) (D := -1)
    (A := [[0, -1, 0, 0], [-1, 0, 0, 0], [0, 0, -1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ _ => (probRest_sq).ge

/-- The sector 7 at external square `0`. -/
theorem famsRest7 : probRest.FamsOn 7 ((tab7.polyU ++ tab7.polyΦ).map Prod.fst) rows7 :=
  Prob.famsOn_of_ok (τ := tab7) (U := rows7) (w := [16, 16, 16, 16])
    (h := 17) (C := cone7) (D := -1)
    (A := [[-1, -1, -1, 0], [0, -1, 0, 0], [-1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ _ => (probRest_sq).ge

theorem order0 : HasOrder 2845272668023 false 0 :=
  hasOrder_zero famsOn41 (by decide +kernel) (by decide +kernel)

theorem order1 : HasOrder 1401879558007 false 0 :=
  hasOrder_zero famsOn20 (by decide +kernel) (by decide +kernel)

theorem order2 : HasOrder 2501406848887 false 0 :=
  hasOrder_zero famsOn36 (by decide +kernel) (by decide +kernel)

theorem order3 : HasOrder 2501423626103 false 0 :=
  hasOrder_zero famsOn36 (by decide +kernel) (by decide +kernel)

theorem order4 : HasOrder 2570126325623 false 0 :=
  hasOrder_zero famsOn37 (by decide +kernel) (by decide +kernel)

theorem order5 : HasOrder 2570126329719 false 0 :=
  hasOrder_zero famsOn37 (by decide +kernel) (by decide +kernel)

theorem order6 : HasOrder 1470599034743 false 0 :=
  hasOrder_zero famsOn21 (by decide +kernel) (by decide +kernel)

theorem order7 : HasOrder 2363984672631 false 0 :=
  hasOrder_zero famsOn34 (by decide +kernel) (by decide +kernel)

theorem order8 : HasOrder 2432688420727 false 0 :=
  hasOrder_zero famsOn35 (by decide +kernel) (by decide +kernel)

theorem order9 : HasOrder 2501406852983 false 0 :=
  hasOrder_zero famsOn36 (by decide +kernel) (by decide +kernel)

theorem order10 : HasOrder 2501406849143 false 0 :=
  hasOrder_zero famsOn36 (by decide +kernel) (by decide +kernel)

theorem order11 : HasOrder 2707565279095 false 0 :=
  hasOrder_zero famsOn39 (by decide +kernel) (by decide +kernel)

theorem order12 : HasOrder 2707565344631 false 0 :=
  hasOrder_zero famsOn39 (by decide +kernel) (by decide +kernel)

theorem order13 : HasOrder 439804659847 false 0 :=
  hasOrder_zero famsOn6 (by decide +kernel) (by decide +kernel)

theorem order14 : HasOrder 508524136583 false 0 :=
  hasOrder_zero famsOn7 (by decide +kernel) (by decide +kernel)

theorem order15 : HasOrder 645963217015 false 0 :=
  hasOrder_zero famsOn9 (by decide +kernel) (by decide +kernel)

theorem order16 : HasOrder 645963221111 false 0 :=
  hasOrder_zero famsOn9 (by decide +kernel) (by decide +kernel)

theorem order17 : HasOrder 714682693751 false 0 :=
  hasOrder_zero famsOn10 (by decide +kernel) (by decide +kernel)

theorem order18 : HasOrder 714682697847 false 0 :=
  hasOrder_zero famsOn10 (by decide +kernel) (by decide +kernel)

theorem order19 : HasOrder 852121651319 false 0 :=
  hasOrder_zero famsOn12 (by decide +kernel) (by decide +kernel)

theorem order20 : HasOrder 1058280081271 false 0 :=
  hasOrder_zero famsOn15 (by decide +kernel) (by decide +kernel)

theorem order21 : HasOrder 1126999558007 false 0 :=
  hasOrder_zero famsOn16 (by decide +kernel) (by decide +kernel)

theorem order22 : HasOrder 1333157988215 false 0 :=
  hasOrder_zero famsOn19 (by decide +kernel) (by decide +kernel)

theorem order23 : HasOrder 714682759287 false 0 :=
  hasOrder_zero famsOn10 (by decide +kernel) (by decide +kernel)

theorem order24 : HasOrder 1126999623543 false 0 :=
  hasOrder_zero famsOn16 (by decide +kernel) (by decide +kernel)

theorem order25 : HasOrder 1126999562103 false 0 :=
  hasOrder_zero famsOn16 (by decide +kernel) (by decide +kernel)

/-- The orders for the point 26. -/
def poles26 : List (List ℤ × ℕ × ℕ) := [
  ([1, -1, -1, -1, 1, 1, 1], 3, 1), ([1, 0, -1, -1, 1, 1, 1], 3, 2), ([1, 0, 0, -1, 1, 1, 1], 3,
  3), ([1, 0, 0, 0, 1, 1, 1], 3, 1), ([1, 1, 0, 0, 1, 1, 1], 2, 2), ([1, 1, 1, 0, 1, 1, 1], 1, 3),
  ([1, 1, 1, 1, 1, 1, 1], 0, 0)]

theorem order26 : HasOrder 27487790967 false 3 :=
  hasOrder same_sectors (fun _ _ => prob_sq) famsOn0 (T := poles26) (by decide +kernel)
    (by decide +kernel)

/-- The orders for the point 27. -/
def poles27 : List (List ℤ × ℕ × ℕ) := [
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 1, 19), ([1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 0, 0)]

theorem order27 : HasOrder 1745475827575 false 1 :=
  hasOrder same_sectors (fun _ _ => prob_sq) famsOn25 (T := poles27) (by decide +kernel)
    (by decide +kernel)

theorem order28 : HasOrder 1745476876151 false 0 :=
  hasOrder_zero famsOn25 (by decide +kernel) (by decide +kernel)

theorem order29 : HasOrder 1745475831671 false 0 :=
  hasOrder_zero famsOn25 (by decide +kernel) (by decide +kernel)

/-- The orders for the point 30. -/
def poles30 : List (List ℤ × ℕ × ℕ) := [
  ([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1, 5), ([1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 0, 0)]

theorem order30 : HasOrder 2020354783095 false 1 :=
  hasOrder same_sectors (fun _ _ => prob_sq) famsOn29 (T := poles30) (by decide +kernel)
    (by decide +kernel)

theorem order31 : HasOrder 2226513213303 false 0 :=
  hasOrder_zero famsOn32 (by decide +kernel) (by decide +kernel)

theorem order32 : HasOrder 2432687372151 false 0 :=
  hasOrder_zero famsOn35 (by decide +kernel) (by decide +kernel)

theorem order33 : HasOrder 2432704149367 false 0 :=
  hasOrder_zero famsOn35 (by decide +kernel) (by decide +kernel)

theorem order34 : HasOrder 2982711621495 false 0 :=
  hasOrder_zero famsOn43 (by decide +kernel) (by decide +kernel)

theorem order35 : HasOrder 2982980056951 false 0 :=
  hasOrder_zero famsOn43 (by decide +kernel) (by decide +kernel)

/-- The orders for the point 36. -/
def poles36 : List (List ℤ × ℕ × ℕ) := [
  ([1, 1, 1, 0, -1, -1, -2, 1, 1, 1, 1], 3, 4), ([1, 1, 1, 1, 0, 0, -1, 1, 1, 1, 1], 2, 6), ([1,
  1, 1, 1, 0, 1, 0, 1, 1, 1, 1], 2, 4), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 0, 0), ([1, 1, 1, 1,
  1, 1, 0, 1, 1, 1, 1], 1, 6), ([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1], 2, 5), ([1, 1, 1, 1, 1, -1, -1,
  1, 1, 1, 1], 2, 5), ([1, 1, 1, 1, 1, 0, -1, 1, 1, 1, 1], 2, 6), ([1, 1, 1, 0, 0, -1, -1, 1, 1,
  1, 1], 3, 5), ([1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], 3, 3), ([1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1], 1,
  4), ([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1], 1, 5), ([1, 1, 1, 1, 0, -1, -2, 1, 1, 1, 1], 2, 5), ([1,
  1, 1, 1, 0, 1, -1, 1, 1, 1, 1], 2, 6), ([1, 1, 1, 1, 0, 0, -2, 1, 1, 1, 1], 2, 6), ([1, 1, 1, 1,
  1, 1, -1, 1, 1, 1, 1], 1, 6)]

theorem order36 : HasOrder 164926748535 true 3 :=
  hasOrder same_rest (fun _ _ => probRest_sq) famsRest2 (T := poles36) (by decide +kernel)
    (by decide +kernel)

/-- The orders for the point 37. -/
def poles37 : List (List ℤ × ℕ × ℕ) := [
  ([1, 1, 1, 0, 1, 0, 0, -1, 1, 0, 0, -1, 0, -1, -1, -2], 3, 7), ([1, 1, 1, 0, 1, 1, 1, 0, 1, 0,
  1, -1, 1, 0, 1, -1], 3, 11), ([1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0], 3, 3), ([1, 1,
  1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1], 1, 7), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1], 0, 0), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1], 1, 11), ([1, 1, 1, 1, 1, 1, 1, 0,
  1, 1, 1, 1, 1, 1, 1, 0], 2, 7), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 1, 15), ([1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0], 2, 11), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1,
  0, 1, 0], 3, 9), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 1, 13), ([1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 2, 13), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, -1], 2,
  15), ([1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, -1, 1, 1, 0, -1], 3, 11), ([1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 0, 0, 1, 1, 0, 0], 3, 10), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 1, 14), ([1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 2, 14), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1,
  0, -1], 2, 15), ([1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, -1, 1, -1], 3, 13), ([1, 1, 1, 1, 1, 0,
  1, 0, 1, 1, 1, 1, 1, 0, 1, 0], 3, 5), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, -1], 2,
  15), ([1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, -1, -1], 3, 14), ([1, 1, 1, 1, 1, 1, 0, 0, 1,
  1, 1, 1, 1, 1, 0, 0], 3, 6), ([1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, -1, 0, -1], 3, 13), ([1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], 3, 12), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1,
  0, 0, -1], 2, 15), ([1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1], 3, 14), ([1, 1, 1, 1, 1,
  1, 1, 1, 1, 0, 0, -1, 1, 0, 0, -1], 3, 11), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, -1],
  2, 15), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, -1, 0, -1], 3, 13), ([1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 0, 0, 0, 0, -1, -1], 3, 14), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, -1, 0, -1, -1, -2], 3,
  11), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, -1, 1, -1], 3, 13), ([1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 0, 1, 0, 1, -1], 2, 15), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, -1, -1], 3, 14), ([1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, -1], 2, 15), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
  -1, 0, -1], 3, 13), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1], 2, 15), ([1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1], 3, 14), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, -1, -1,
  -2], 3, 13), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, -1], 2, 15), ([1, 1, 1, 1, 1, 1, 1,
  0, 1, 1, 1, 1, 1, 1, 0, -1], 2, 15), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1], 2,
  14), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1], 2, 15), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1,
  1, 0, 1, 0, -1, -2], 2, 14), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, -1], 2, 15), ([1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, -1], 2, 15), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
  1, -1], 2, 15), ([1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, -2], 2, 15), ([1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, -1], 1, 15)]

theorem order37 : HasOrder 508524132215 true 3 :=
  hasOrder same_rest (fun _ _ => probRest_sq) famsRest7 (T := poles37) (by decide +kernel)
    (by decide +kernel)

end QED.FourLoop.QuenchedLoop.Num.Rel
