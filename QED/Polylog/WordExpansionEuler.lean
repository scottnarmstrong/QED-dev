/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionRays
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Functions that vanish to first order on a face

Coordinates `X = log x`, `Y = -log y ≥ 0`, `ρ = x / (y (1 + x))`. If `f` tends to `0` at `x = ∞` and
`x ∂ₓ f = F / ρ` with `F` in the class `WexpMem M`, then `ρ f` is in the class
(`WexpMem.of_decay`). So `f` is `O(y)` for fixed `x`, up to logarithms.

The proof uses two operators on the class: the primitive in `X` with regularized value `0` at
`X = ∞` (`WexpMem.prim_top`), and `F ↦ ∫₀^∞ exp (-u) F (X + u) du`, which solves `S' = S - F`
(`WexpMem.euler`).
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

variable {M : Set ℝ} {a : ℝ} {f F : ℝ → ℝ → ℝ}

/-- `S` solves `S' = S - F`. -/
def WexpEuler (S F : ℝ → ℝ → ℝ) : Prop :=
  ∀ Y, 0 ≤ Y → ∀ X, HasDerivAt (fun X => S X Y) (S X Y - F X Y) X

/-- The equation `S' = S - P` for polynomials. -/
theorem WexpPoly.euler {P : ℝ → ℝ → ℝ} (hP : WexpPoly a P) : ∃ S, WexpPoly a S ∧
    ∀ X Y, HasDerivAt (fun X => S X Y) (S X Y - P X Y) X := by
  induction hP with
  | mono k c hc C h =>
    induction k with
    | zero =>
      refine ⟨fun X Y => c Y * X ^ 0, .mono 0 c hc C h, fun X Y => ?_⟩
      simp only [pow_zero, mul_one, sub_self]
      exact hasDerivAt_const X (c Y)
    | succ k ih =>
      obtain ⟨S, h1, h2⟩ := ih
      refine ⟨_, (WexpPoly.mono (k + 1) c hc C h).add (h1.const_mul (k + 1)), fun X Y => ?_⟩
      refine (((hasDerivAt_pow (k + 1) X).const_mul (c Y)).add
        ((h2 X Y).const_mul ((k : ℝ) + 1))).congr_deriv ?_
      push_cast
      ring
  | add _ _ h1 h2 =>
    obtain ⟨S, h1, h3⟩ := h1
    obtain ⟨T, h2, h4⟩ := h2
    exact ⟨_, h1.add h2, fun X Y => ((h3 X Y).add (h4 X Y)).congr_deriv (by ring)⟩

/-- The integrand of the operator, for functions that grow more slowly than `exp X`. -/
theorem wexp_euler_bound {g : ℝ → ℝ} {C ε : ℝ} (hg : ∀ X, |g X| ≤ C * exp (ε * |X|)) (X : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    ‖exp (-u) * g (X + u)‖ ≤ C * exp (|ε| * |X|) * exp (-(1 - ε) * u) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hg 0)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
  have h3 : ε * |X + u| ≤ |ε| * |X| + ε * u := by
    rcases le_total 0 ε with h | h
    · rw [abs_of_nonneg h]
      have := abs_add_le X u
      rw [abs_of_nonneg hu] at this
      nlinarith
    · rw [abs_of_nonpos h]
      have : u - |X| ≤ |X + u| := by
        have := neg_abs_le X
        linarith [le_abs_self (X + u)]
      nlinarith
  calc
    _ ≤ exp (-u) * (C * exp (|ε| * |X| + ε * u)) := by
      refine mul_le_mul_of_nonneg_left ((hg _).trans ?_) (exp_pos _).le
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 h3) hC
    _ = _ := by
      rw [mul_left_comm, ← exp_add, mul_assoc, ← exp_add]
      ring_nf

theorem wexp_euler_integrable {g : ℝ → ℝ} (hc : Continuous g) {C ε : ℝ} (hε : ε < 1)
    (hg : ∀ X, |g X| ≤ C * exp (ε * |X|)) (X : ℝ) :
    IntegrableOn (fun u => exp (-u) * g (X + u)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.2 hε)) 0).const_mul
    (C * exp (|ε| * |X|))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact wexp_euler_bound hg X (le_of_lt hu)

/-- A solution of `S' = S - e` that grows more slowly than `exp X` is the integral of `e`. -/
theorem wexp_euler_eq {S e : ℝ → ℝ} (hS : ∀ X, HasDerivAt S (S X - e X) X) (he : Continuous e)
    {C ε : ℝ} (hε : ε < 1) (h1 : ∀ X, |S X| ≤ C * exp (ε * |X|))
    (h2 : ∀ X, |e X| ≤ C * exp (ε * |X|)) (X : ℝ) :
    ∫ u in Ioi (0 : ℝ), exp (-u) * e (X + u) = S X := by
  have hd : 0 < 1 - ε := sub_pos.2 hε
  have hi := wexp_euler_integrable he hε h2 X
  have h4 (u : ℝ) : HasDerivAt (fun u => -(exp (-u) * S (X + u))) (exp (-u) * e (X + u)) u := by
    have h5 := (hS (X + u)).comp_const_add X u
    refine (((hasDerivAt_neg u).exp).mul h5).neg.congr_deriv ?_
    ring
  have h6 : Tendsto (fun u => -(exp (-u) * S (X + u))) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg (squeeze_zero_norm' ?_ (a := fun u =>
      C * exp (|ε| * |X|) * exp (-(1 - ε) * u)) ?_)
    · filter_upwards [eventually_ge_atTop 0] with u hu using wexp_euler_bound h1 X hu
    · simpa using (tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hd))).const_mul (C * exp (|ε| * |X|))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => h4 u) hi h6]
  simp

/-- The operator `S` on a function with a one-sided rate below `1`. -/
theorem wexp_euler_rate {e : ℝ → ℝ} {C ε : ℝ} (hε : ε < 1)
    (h : ∀ X, |e X| ≤ C * exp (ε * X)) (X : ℝ) :
    |∫ u in Ioi (0 : ℝ), exp (-u) * e (X + u)| ≤ C / (1 - ε) * exp (ε * X) := by
  have hd : 0 < 1 - ε := sub_pos.2 hε
  have h1 : ∫ u in Ioi (0 : ℝ), C * exp (ε * X) * exp (-(1 - ε) * u) =
      C / (1 - ε) * exp (ε * X) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hd)]
    field_simp
    simp
  rw [← h1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).const_mul
    _) (ae_of_all _ fun u => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
  calc
    _ ≤ exp (-u) * (C * exp (ε * (X + u))) := mul_le_mul_of_nonneg_left (h _) (exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← exp_add, mul_assoc, ← exp_add]; ring_nf

/-- **The operator `S` on the uniform class.** -/
theorem WexpFam.euler (hF : WexpFam a F) : ∃ S, WexpFam a S ∧ WexpEuler S F := by
  set S : ℝ → ℝ → ℝ := fun X Y => ∫ u in Ioi (0 : ℝ), exp (-u) * F (X + u) Y with hSdef
  have hgr {G : ℝ → ℝ → ℝ} (hG : WexpGrow a G) (Y : ℝ) (hY : 0 ≤ Y) :
      ∃ C, ∀ X, |G X Y| ≤ C * exp (1 / 2 * |X|) := by
    obtain ⟨C, _, h⟩ := hG (1 / 2) (by norm_num)
    exact ⟨C * exp (a * Y), fun X => (h X Y hY).trans_eq (by rw [exp_add]; ring)⟩
  have hd (Y : ℝ) (hY : 0 ≤ Y) (X : ℝ) : HasDerivAt (fun X => S X Y) (S X Y - F X Y) X := by
    obtain ⟨C, hC⟩ := hgr hF.grow Y hY
    have hc := hF.cont Y hY
    have hi : IntegrableOn (fun t => exp (-t) * F t Y) (Ioi 0) := by
      simpa using wexp_euler_integrable hc (by norm_num) hC 0
    have hc' : Continuous fun t => exp (-t) * F t Y := by fun_prop
    have h1 (X : ℝ) : S X Y =
        exp X * ((∫ t in Ioi (0 : ℝ), exp (-t) * F t Y) - ∫ t in (0 : ℝ)..X, exp (-t) * F t Y) := by
      have h2 : S X Y = exp X * ∫ t in Ioi X, exp (-t) * F t Y := by
        have := (measurePreserving_add_left volume X).setIntegral_preimage_emb
          (measurableEmbedding_addLeft X) (fun t => exp (-t) * F t Y) (Ioi X)
        rw [← this, ← integral_const_mul]
        simp only [preimage_const_add_Ioi, sub_self, hSdef]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        simp only [neg_add, exp_add]
        rw [← mul_assoc, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      have hiX : IntegrableOn (fun t => exp (-t) * F t Y) (Ioi X) := by
        rcases le_total 0 X with h | h
        · exact hi.mono_set (Ioi_subset_Ioi h)
        · rw [← Ioc_union_Ioi_eq_Ioi h]
          exact ((hc'.intervalIntegrable X 0).1).union hi
      rw [h2, ← intervalIntegral.integral_Ioi_sub_Ioi' hi hiX]
      ring
    have h3 := (Real.hasDerivAt_exp X).mul ((intervalIntegral.integral_hasDerivAt_right
      (hc'.intervalIntegrable 0 X) (hc'.stronglyMeasurableAtFilter _ _)
      hc'.continuousAt).const_sub (∫ t in Ioi (0 : ℝ), exp (-t) * F t Y))
    have h4 : (fun X => S X Y) = fun X => exp X * ((∫ t in Ioi (0 : ℝ), exp (-t) * F t Y) -
        ∫ t in (0 : ℝ)..X, exp (-t) * F t Y) := funext h1
    rw [h4]
    refine h3.congr_deriv ?_
    rw [h1 X, exp_neg]
    field_simp
    ring
  have hm : Measurable (Function.uncurry S) := by
    have h : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) =>
        exp (-u) * F (p.1 + u) p.2) := by
      refine Measurable.stronglyMeasurable ?_
      exact (measurable_exp.comp measurable_snd.neg).mul (hF.meas.comp
        (((measurable_fst.comp measurable_fst).add measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)))
    exact (h.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable
  have hend {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {P : ℝ → ℝ → ℝ} (hP : WexpPoly a P)
      (h1 : WexpRate ς a fun X Y => F X Y - P X Y) :
      ∃ Q, WexpPoly a Q ∧ WexpRate ς a fun X Y => S X Y - Q X Y := by
    obtain ⟨Q, hQ, h2⟩ := hP.euler
    obtain ⟨e, he, h1⟩ := h1
    refine ⟨Q, hQ, min e 1, lt_min he one_pos, fun ε h3 h4 => ?_⟩
    obtain ⟨C, hC, h1⟩ := h1 ε h3 (h4.trans_le (min_le_left _ _))
    have h5 : ς * ε < 1 := by
      have := h4.trans_le (min_le_right _ _)
      rcases hς with rfl | rfl <;> linarith
    refine ⟨C / (1 - ς * ε), div_nonneg hC (sub_pos.2 h5).le, fun X Y hY => ?_⟩
    obtain ⟨C₁, hC₁⟩ := hgr hF.grow Y hY
    obtain ⟨C₂, hC₂⟩ := hgr hP.grow Y hY
    obtain ⟨C₃, hC₃⟩ := hgr hQ.grow Y hY
    have h6 : Q X Y = ∫ u in Ioi (0 : ℝ), exp (-u) * P (X + u) Y :=
      (wexp_euler_eq (S := fun X => Q X Y) (e := fun X => P X Y) (C := max C₂ C₃)
        (ε := 1 / 2) (fun X => h2 X Y) (hP.continuous Y) (by norm_num)
        (fun X => (hC₃ X).trans (by gcongr; exact le_max_right _ _))
        (fun X => (hC₂ X).trans (by gcongr; exact le_max_left _ _)) X).symm
    have h7 : S X Y - Q X Y = ∫ u in Ioi (0 : ℝ), exp (-u) * (F (X + u) Y - P (X + u) Y) := by
      rw [h6, ← integral_sub (wexp_euler_integrable (hF.cont Y hY) (by norm_num) hC₁ X)
        (wexp_euler_integrable (hP.continuous Y) (by norm_num) hC₂ X)]
      simp only [mul_sub]
    beta_reduce
    rw [h7]
    refine (wexp_euler_rate (e := fun X => F X Y - P X Y) (C := C * exp (a * Y)) h5
      (fun X => (h1 X Y hY).trans_eq (by rw [exp_add]; ring)) X).trans_eq ?_
    rw [exp_add]
    ring
  obtain ⟨P, hP, h1⟩ := hF.left
  obtain ⟨Q, hQ, h2⟩ := hF.right
  exact ⟨S, ⟨hm, fun Y hY => continuous_iff_continuousAt.2 fun X => (hd Y hY X).continuousAt,
    hend (.inl rfl) hP h1, hend (.inr rfl) hQ h2⟩, hd⟩

/-- **The operator `S` on the class with rays.** -/
theorem WexpMem.euler (hF : WexpMem M F) : ∃ S, WexpMem M S ∧ WexpEuler S F := by
  induction hF with
  | @ray k m hm h hh =>
    obtain ⟨S, h1, h2⟩ := WexpFam.euler hh
    refine ⟨_, .ray k hm (WexpE.of_fam h1), fun Y hY X => ?_⟩
    exact (((h2 0 le_rfl (X + m * Y)).comp_add_const X (m * Y)).const_mul (Y ^ k)).congr_deriv
      (by ring)
  | small ha hs =>
    obtain ⟨S, h1, h2⟩ := hs.euler
    exact ⟨S, .small ha h1, h2⟩
  | add _ _ h1 h2 =>
    obtain ⟨S, h1, h3⟩ := h1
    obtain ⟨T, h2, h4⟩ := h2
    exact ⟨_, h1.add h2, fun Y hY X => ((h3 Y hY X).add (h4 Y hY X)).congr_deriv (by ring)⟩
  | congr _ hfg h1 =>
    obtain ⟨S, h1, h2⟩ := h1
    exact ⟨S, h1, fun Y hY X => hfg X Y hY ▸ h2 Y hY X⟩

/-- The primitive in `X` with regularized value `0` at `X = ∞`. -/
theorem WexpMem.prim_top (h0 : 0 ∈ M) (hF : WexpMem M F) : ∃ G, WexpMem M G ∧ ∀ Y, 0 ≤ Y →
    (∀ X, HasDerivAt (fun X => G X Y) (F X Y) X) ∧
      MwordReg (𝓝[>] 0) (fun x => G (-log x) Y) 0 := by
  obtain ⟨G, h1, h2⟩ := WexpMem.prim (M := {m | -m ∈ M}) (by simpa using h0)
    (hF.neg (M' := {m | -m ∈ M}) fun m hm => by simpa using hm)
  refine ⟨_, (h1.neg (M' := M) fun m hm => hm).mul_const (-1), fun Y hY => ⟨fun X => ?_, ?_⟩⟩
  · refine ((((h2 Y hY).1 (-X)).comp X (hasDerivAt_neg X)).const_mul (-1)).congr_deriv ?_
    simp
  · simpa using (h2 Y hY).2.const_mul (-1)

/-- **Functions that vanish to first order on the face `y = 0`.** With `x = exp X` and
`y = exp (-Y)` the factor is `x / (y (1 + x))`. -/
theorem WexpMem.of_decay (h0 : 0 ∈ M) (hF : WexpMem M F)
    (hd : ∀ Y, 0 ≤ Y → ∀ X,
      HasDerivAt (fun X => f X Y) (exp (-Y) * (1 + exp (-X)) * F X Y) X)
    (ht : ∀ Y, 0 ≤ Y → Tendsto (fun X => f X Y) atTop (𝓝 0)) :
    WexpMem M fun X Y => exp Y * (exp X * (exp X + 1)⁻¹) * f X Y := by
  obtain ⟨P, h1, h2⟩ := hF.prim_top h0
  obtain ⟨S, h3, h4⟩ := hF.euler
  have k1 : WexpMem M fun X _ => exp X * (exp X + 1)⁻¹ :=
    (WexpMem.ray 0 h0 (wexpE_kernel one_pos)).congr fun X Y _ => by simp
  have k2 := (WexpMem.const h0 1).sub k1
  refine ((k1.mul h1).sub (k2.mul h3)).congr fun X Y hY => ?_
  have key : exp Y * f X Y = P X Y - exp (-X) * S X Y := by
    have hΔ (X : ℝ) : HasDerivAt (fun X => exp Y * f X Y - P X Y + exp (-X) * S X Y) 0 X := by
      refine ((((hd Y hY X).const_mul (exp Y)).sub ((h2 Y hY).1 X)).add
        (((hasDerivAt_neg X).exp).mul (h4 Y hY X))).congr_deriv ?_
      rw [exp_neg Y]
      field_simp
      ring
    set K := exp Y * f 0 Y - P 0 Y + exp (-0) * S 0 Y with hK
    have hconst (X : ℝ) : exp Y * f X Y - P X Y + exp (-X) * S X Y = K :=
      is_const_of_deriv_eq_zero (fun X => (hΔ X).differentiableAt) (fun X => (hΔ X).deriv) X 0
    have hS0 : Tendsto (fun X => exp (-X) * S X Y) atTop (𝓝 0) := by
      obtain ⟨C, _, hC⟩ := (WexpFam.grow (h3.fix hY)) (1 / 2) (by norm_num)
      refine squeeze_zero_norm' ?_ (a := fun X => C * exp (-(1 / 2) * X)) ?_
      · filter_upwards [eventually_ge_atTop 0] with X hX
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
        refine (mul_le_mul_of_nonneg_left (hC X 0 le_rfl) (exp_pos _).le).trans_eq ?_
        rw [mul_left_comm, ← exp_add, abs_of_nonneg hX]
        ring_nf
      · simpa using (tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (r := -(1 / 2 : ℝ)) (by norm_num))).const_mul C
    have hP0 : Tendsto (fun X => P X Y) atTop (𝓝 (-K)) := by
      have := (((ht Y hY).const_mul (exp Y)).add hS0).sub_const K
      simp only [mul_zero, zero_add, zero_sub] at this
      exact this.congr fun X => by linarith [hconst X]
    have hK0 : -K = 0 := (h2 Y hY).2.eq_of_tendsto_zero
      (hP0.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero))
    linarith [hconst X]
  have hX := exp_pos X
  calc
    _ = exp X * (exp X + 1)⁻¹ * (P X Y - exp (-X) * S X Y) := by
      rw [exp_neg]
      field_simp
      ring
    _ = _ := by rw [← key]; ring

end QED.Polylog

end
