/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionRate
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform expansions at both ends

`WexpFam a f` (coordinates `X = log x`, `Y = -log y`): `f` has an expansion in powers of `X` at both
ends of the line, with coefficients and exponential remainders that are `O(exp (a Y))`, uniformly in
`Y ≥ 0`. `WexpE h` is the case without the variable `Y`. Both classes are closed under products and
under the regularized primitive in `X`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

/-- Expansions in `X` at both ends, uniform in `Y` up to the factor `exp (a Y)`. -/
structure WexpFam (a : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  cont : ∀ Y, 0 ≤ Y → Continuous fun X => f X Y
  left : ∃ P, WexpPoly a P ∧ WexpRate 1 a fun X Y => f X Y - P X Y
  right : ∃ Q, WexpPoly a Q ∧ WexpRate (-1) a fun X Y => f X Y - Q X Y

/-- The one-variable class. -/
def WexpE (h : ℝ → ℝ) : Prop := WexpFam 0 fun X _ => h X

/-- `G` is a primitive of `f` in `X` whose regularized value at `X = -∞` is `0`. -/
def WexpPrim (G f : ℝ → ℝ → ℝ) : Prop :=
  ∀ Y, 0 ≤ Y → (∀ X, HasDerivAt (fun X => G X Y) (f X Y) X) ∧
    MwordReg (𝓝[>] 0) (fun x => G (log x) Y) 0

/-- A rate at `-∞` gives a regularized value `0`. -/
theorem wexp_reg_of_rate {e : ℝ → ℝ} {C ε : ℝ} (hε : 0 < ε) (h : ∀ X, |e X| ≤ C * exp (ε * X)) :
    MwordReg (𝓝[>] 0) (fun x => e (log x)) 0 := by
  refine mwordReg_of_le_zero (A := C) (g := fun _ => 0) hε ?_ (mwordReg_const _ 0)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [sub_zero, rpow_def_of_pos hx, mul_comm (log x)]
  exact h _

theorem wexp_split (C u v : ℝ) : C * exp (u + v) = C * exp v * exp u := by
  rw [exp_add]; ring

namespace WexpFam

variable {a b : ℝ} {f g : ℝ → ℝ → ℝ}

theorem grow (hf : WexpFam a f) : WexpGrow a f := by
  obtain ⟨P, hP, h1⟩ := hf.left
  obtain ⟨Q, hQ, h2⟩ := hf.right
  exact .of_rate hP.grow h1 hQ.grow h2

theorem mono (hf : WexpFam a f) (hab : a ≤ b) : WexpFam b f := by
  obtain ⟨P, hP, h1⟩ := hf.left
  obtain ⟨Q, hQ, h2⟩ := hf.right
  exact ⟨hf.meas, hf.cont, ⟨P, hP.mono_right hab, h1.mono hab⟩, ⟨Q, hQ.mono_right hab, h2.mono hab⟩⟩

theorem of_poly {P : ℝ → ℝ → ℝ} (hP : WexpPoly a P) : WexpFam a P :=
  ⟨hP.measurable, fun Y _ => hP.continuous Y, ⟨P, hP, by simpa using .zero⟩,
    ⟨P, hP, by simpa using .zero⟩⟩

theorem add (hf : WexpFam a f) (hg : WexpFam a g) : WexpFam a fun X Y => f X Y + g X Y := by
  obtain ⟨P, hP, h1⟩ := hf.left
  obtain ⟨Q, hQ, h2⟩ := hf.right
  obtain ⟨P', hP', h1'⟩ := hg.left
  obtain ⟨Q', hQ', h2'⟩ := hg.right
  exact ⟨hf.meas.add hg.meas, fun Y hY => (hf.cont Y hY).add (hg.cont Y hY),
    ⟨_, hP.add hP', (h1.add h1').congr fun X Y _ => by ring⟩,
    ⟨_, hQ.add hQ', (h2.add h2').congr fun X Y _ => by ring⟩⟩

theorem mul (hf : WexpFam a f) (hg : WexpFam b g) :
    WexpFam (a + b) fun X Y => f X Y * g X Y := by
  obtain ⟨P, hP, h1⟩ := hf.left
  obtain ⟨Q, hQ, h2⟩ := hf.right
  obtain ⟨P', hP', h1'⟩ := hg.left
  obtain ⟨Q', hQ', h2'⟩ := hg.right
  refine ⟨hf.meas.mul hg.meas, fun Y hY => (hf.cont Y hY).mul (hg.cont Y hY),
    ⟨_, hP.mul hP', ((h1.mul_grow (.inl rfl) hg.grow).add
      ((h1'.mul_grow (.inl rfl) hP.grow).mono (add_comm b a).le)).congr fun X Y _ => by ring⟩,
    ⟨_, hQ.mul hQ', ((h2.mul_grow (.inr rfl) hg.grow).add
      ((h2'.mul_grow (.inr rfl) hQ.grow).mono (add_comm b a).le)).congr fun X Y _ => by ring⟩⟩

/-- **Closure under the regularized primitive.** -/
theorem prim (hf : WexpFam a f) : ∃ G, WexpFam a G ∧ WexpPrim G f := by
  obtain ⟨P, hP, h1⟩ := hf.left
  obtain ⟨Q, hQ, h2⟩ := hf.right
  obtain ⟨P₁, hP₁, dP, rP, zP⟩ := hP.prim
  obtain ⟨Q₁, hQ₁, dQ, rQ, zQ⟩ := hQ.prim
  set e : ℝ → ℝ → ℝ := fun X Y => f X Y - P X Y with he
  have hem : Measurable (Function.uncurry e) := hf.meas.sub hP.measurable
  have hec (Y : ℝ) (hY : 0 ≤ Y) : Continuous fun X => e X Y := (hf.cont Y hY).sub (hP.continuous Y)
  set I : ℝ → ℝ → ℝ := fun X Y => ∫ t in Iic X, e t Y with hI
  have hIm : Measurable (Function.uncurry I) := by
    have h : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) =>
        (Iic p.1).indicator (fun t => e t p.2) t) := by
      refine Measurable.stronglyMeasurable ?_
      have : (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) =>
            (Iic p.1).indicator (fun t => e t p.2) t) =
          {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1}.indicator fun q => e q.2 q.1.2 := by
        ext q; simp [Function.uncurry, indicator]
      rw [this]
      exact (hem.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    convert (h.integral_prod_right (ν := volume)).measurable using 1
    ext p
    simp only [Function.uncurry, hI]
    rw [integral_indicator measurableSet_Iic]
  -- the bound of the error primitive for one rate
  have hint {ε C : ℝ} (hε : 0 < ε) (hC : ∀ X Y : ℝ, 0 ≤ Y → |e X Y| ≤ C * exp (1 * ε * X + a * Y))
      (Y : ℝ) (hY : 0 ≤ Y) : (∀ X, HasDerivAt (fun X => I X Y) (e X Y) X) ∧
      Tendsto (fun X => I X Y) atBot (𝓝 0) := by
    have hbd (X : ℝ) : |e X Y| ≤ C * exp (a * Y) * exp (ε * X) := by
      simpa only [wexp_split, one_mul] using hC X Y hY
    have hi (X : ℝ) : IntegrableOn (fun t => e t Y) (Iic X) := by
      refine ((integrableOn_exp_mul_Iic hε X).const_mul (C * exp (a * Y))).mono'
        (hec Y hY).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs]
      exact hbd t
    refine ⟨fun X => ?_, ?_⟩
    · have h3 : (fun X => I X Y) = fun X => I 0 Y + ∫ t in (0 : ℝ)..X, e t Y := by
        ext X
        rw [← intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi X)]
        ring
      rw [h3]
      exact (intervalIntegral.integral_hasDerivAt_right ((hec Y hY).intervalIntegrable _ _)
        ((hec Y hY).stronglyMeasurableAtFilter _ _) (hec Y hY).continuousAt).const_add _
    · have h3 (X : ℝ) : ‖I X Y‖ ≤ C * exp (a * Y) * (exp (ε * X) / ε) := by
        rw [← integral_exp_mul_Iic hε, ← integral_const_mul]
        refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hε X).const_mul _)
          (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs]
        exact hbd t
      refine squeeze_zero_norm h3 ?_
      simpa using ((tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)).div_const ε).const_mul
        (C * exp (a * Y))
  obtain ⟨e₁, he₁, k1⟩ := h1
  obtain ⟨e₂, he₂, k2⟩ := h2
  have hbase := hint (half_pos he₁) (k1 _ (half_pos he₁) (half_lt_self he₁)).choose_spec.2
  have hIrate : WexpRate 1 a I := by
    refine ⟨e₁, he₁, fun ε h3 h4 => ?_⟩
    obtain ⟨C, hC, k⟩ := k1 ε h3 h4
    refine ⟨C / ε, by positivity, fun X Y hY => ?_⟩
    have := wexp_left_bound (G := fun X => I X Y) (A := C * exp (a * Y)) h3 (hbase Y hY).1
      (fun X => by simpa only [wexp_split, one_mul] using k X Y hY)
      (hbase Y hY).2 X
    refine this.trans (le_of_eq ?_)
    rw [one_mul, exp_add]
    ring
  set G : ℝ → ℝ → ℝ := fun X Y => P₁ X Y + I X Y with hG
  have hGm : Measurable (Function.uncurry G) := hP₁.measurable.add hIm
  have hGd (Y : ℝ) (hY : 0 ≤ Y) (X : ℝ) : HasDerivAt (fun X => G X Y) (f X Y) X :=
    ((dP X Y).add ((hbase Y hY).1 X)).congr_deriv (by simp [he])
  -- the constant at the right end
  have hDd (Y : ℝ) (hY : 0 ≤ Y) (X : ℝ) :
      HasDerivAt (fun X => G X Y - Q₁ X Y) (f X Y - Q X Y) X := (hGd Y hY X).sub (dQ X Y)
  have k2' {ε C : ℝ} (k : ∀ X Y : ℝ, 0 ≤ Y → |f X Y - Q X Y| ≤ C * exp (-1 * ε * X + a * Y))
      (Y : ℝ) (hY : 0 ≤ Y) (X : ℝ) :
      |f X Y - Q X Y| ≤ C * exp (a * Y) * exp (-1 * ε * X) :=
    (k X Y hY).trans (wexp_split _ _ _).le
  have hlim (Y : ℝ) (hY : 0 ≤ Y) : ∃ c, Tendsto (fun X => G X Y - Q₁ X Y) atTop (𝓝 c) := by
    obtain ⟨C, _, k⟩ := k2 _ (half_pos he₂) (half_lt_self he₂)
    exact wexp_right_limit (half_pos he₂) (hDd Y hY) (k2' k Y hY)
  choose! c hc using hlim
  set c' : ℝ → ℝ := (Ici 0).indicator c with hc'
  have hc'eq (Y : ℝ) (hY : 0 ≤ Y) : c' Y = c Y := indicator_of_mem (mem_Ici.2 hY) c
  have hcm : Measurable c' := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) =>
      (Ici (0 : ℝ)).indicator fun Y => G n Y - Q₁ n Y) (fun n => ?_) (tendsto_pi_nhds.2 fun Y => ?_)
    · exact ((hGm.comp (measurable_const.prodMk measurable_id)).sub
        (hQ₁.measurable.comp (measurable_const.prodMk measurable_id))).indicator measurableSet_Ici
    · by_cases hY : 0 ≤ Y
      · simp only [hc', indicator_of_mem (mem_Ici.2 hY)]
        exact (hc Y hY).comp tendsto_natCast_atTop_atTop
      · simp only [hc', indicator_of_notMem (fun h => hY (mem_Ici.1 h))]
        exact tendsto_const_nhds
  have hright : WexpRate (-1) a fun X Y => G X Y - (Q₁ X Y + c' Y) := by
    refine ⟨e₂, he₂, fun ε h3 h4 => ?_⟩
    obtain ⟨C, hC, k⟩ := k2 ε h3 h4
    refine ⟨C / ε, by positivity, fun X Y hY => ?_⟩
    have := wexp_left_bound (G := fun X => G (-X) Y - Q₁ (-X) Y - c Y) (A := C * exp (a * Y))
      (G' := fun X => -(f (-X) Y - Q (-X) Y)) h3 (fun X => ?_) (fun X => ?_) ?_ (-X)
    · beta_reduce
      rw [hc'eq Y hY]
      simp only [neg_neg] at this
      rw [show G X Y - (Q₁ X Y + c Y) = G X Y - Q₁ X Y - c Y by ring]
      refine this.trans (le_of_eq ?_)
      rw [exp_add]
      ring_nf
    · exact (((hDd Y hY (-X)).comp X (hasDerivAt_neg X)).sub_const _).congr_deriv (by ring)
    · rw [abs_neg]
      simpa using k2' k Y hY (-X)
    · simpa using ((hc Y hY).comp tendsto_neg_atBot_atTop).sub_const (c Y)
  refine ⟨G, ⟨hGm, fun Y hY => continuous_iff_continuousAt.2 fun X => (hGd Y hY X).continuousAt,
    ⟨P₁, hP₁, hIrate.congr fun X Y _ => by simp [hG]⟩, ⟨_, hQ₁.add ?_, hright⟩⟩,
    fun Y hY => ⟨hGd Y hY, ?_⟩⟩
  · obtain ⟨C, hC, k⟩ := hright.choose_spec.2 _ (half_pos hright.choose_spec.1)
      (half_lt_self hright.choose_spec.1)
    obtain ⟨D, hD, k'⟩ := hIrate.choose_spec.2 _ (half_pos hIrate.choose_spec.1)
      (half_lt_self hIrate.choose_spec.1)
    simpa using WexpPoly.mono (a := a) 0 c' hcm (C + D) fun Y hY => by
      have h3 := k 0 Y hY
      have h4 := k' 0 Y hY
      simp only [hG, zP, zQ, mul_zero, zero_add] at h3 h4
      have := abs_sub_abs_le_abs_sub (c' Y) (I 0 Y)
      rw [abs_sub_comm] at this
      linarith
  · obtain ⟨C, hC, k⟩ := hIrate.choose_spec.2 _ (half_pos hIrate.choose_spec.1)
      (half_lt_self hIrate.choose_spec.1)
    have h3 := wexp_reg_of_rate (e := fun X => I X Y) (C := C * exp (a * Y))
      (half_pos hIrate.choose_spec.1) fun X => by simpa only [wexp_split, one_mul] using k X Y hY
    simpa using (rP Y).add h3

end WexpFam

namespace WexpE

variable {g h : ℝ → ℝ}

theorem of_fam {f : ℝ → ℝ → ℝ} {a : ℝ} (hf : WexpFam a f) : WexpE fun X => f X 0 := by
  have key {ς : ℝ} {P : ℝ → ℝ → ℝ} (hP : WexpPoly a P)
      (h1 : WexpRate ς a fun X Y => f X Y - P X Y) :
      ∃ P, WexpPoly 0 P ∧ WexpRate ς 0 fun X Y => f X 0 - P X Y := by
    refine ⟨fun X _ => P X 0, ?_, ?_⟩
    · clear h1
      induction hP with
      | mono k c hc C h =>
        exact .mono k (fun _ => c 0) measurable_const |c 0| fun Y _ => by simp
      | add _ _ h h' => exact h.add h'
    · obtain ⟨e, he, k⟩ := h1
      refine ⟨e, he, fun ε h3 h4 => ?_⟩
      obtain ⟨C, hC, k⟩ := k ε h3 h4
      exact ⟨C, hC, fun X Y hY => by simpa using k X 0 le_rfl⟩
  obtain ⟨P, hP, h1⟩ := hf.left
  obtain ⟨Q, hQ, h2⟩ := hf.right
  exact ⟨hf.meas.comp (measurable_fst.prodMk measurable_const), fun _ _ => hf.cont 0 le_rfl,
    key hP h1, key hQ h2⟩

theorem mul (hg : WexpE g) (hh : WexpE h) : WexpE fun X => g X * h X :=
  of_fam (f := fun X _ => g X * h X) (WexpFam.mul hg hh)

theorem add (hg : WexpE g) (hh : WexpE h) : WexpE fun X => g X + h X := WexpFam.add hg hh

theorem const (c : ℝ) : WexpE fun _ => c := .of_poly <| by
  simpa using WexpPoly.mono (a := 0) 0 (fun _ => c) measurable_const |c| fun Y _ => by simp

theorem id : WexpE fun X => X := .of_poly <| by
  simpa using WexpPoly.mono (a := 0) 1 (fun _ => 1) measurable_const 1 fun Y _ => by simp

theorem poly (P : Polynomial ℝ) : WexpE fun X => P.eval X := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    refine (const c).mul ?_
    induction n with
    | zero => simpa using const 1
    | succ n ih => simpa only [pow_succ] using ih.mul id

theorem prim (hh : WexpE h) : ∃ H, WexpE H ∧ (∀ X, HasDerivAt H (h X) X) ∧
    MwordReg (𝓝[>] 0) (fun x => H (log x)) 0 := by
  obtain ⟨G, h1, h2⟩ := WexpFam.prim hh
  exact ⟨_, of_fam h1, (h2 0 le_rfl).1, (h2 0 le_rfl).2⟩

/-- Expansions with polynomial coefficients that do not depend on `Y`. -/
theorem expansion (hh : WexpE h) : ∃ P Q : Polynomial ℝ,
    WexpRate 1 0 (fun X _ => h X - P.eval X) ∧ WexpRate (-1) 0 fun X _ => h X - Q.eval X := by
  have key {ς : ℝ} {P : ℝ → ℝ → ℝ} (hP : WexpPoly 0 P)
      (h1 : WexpRate ς 0 fun X Y => h X - P X Y) :
      ∃ P : Polynomial ℝ, WexpRate ς 0 fun X _ => h X - P.eval X := by
    obtain ⟨R, hR⟩ := hP.restrict 0
    obtain ⟨e, he, k⟩ := h1
    refine ⟨R, e, he, fun ε h3 h4 => ?_⟩
    obtain ⟨C, hC, k⟩ := k ε h3 h4
    exact ⟨C, hC, fun X Y hY => by simpa [hR] using k X 0 le_rfl⟩
  obtain ⟨P, hP, h1⟩ := WexpFam.left hh
  obtain ⟨Q, hQ, h2⟩ := WexpFam.right hh
  obtain ⟨P', h1⟩ := key hP h1
  obtain ⟨Q', h2⟩ := key hQ h2
  exact ⟨P', Q', h1, h2⟩

end WexpE

end QED.Polylog

end
