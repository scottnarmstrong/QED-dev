/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimGauss
public import QED.DimReg.DimMeasure

/-!
# The scalar products on a path, and limits of sums over lists

* `measurable_pathShiftOn`, `abs_pathShiftOn_le`: the shift of the energies is measurable and
  bounded;
* `gramAt_symm`, `gramAt_ext`: the scalar products are symmetric, and `p² = -1`;
* `continuous_gramAt`, `continuous_lineAt`: the scalar products and the lines are continuous in the
  additional component, for any shift of the energies;
* `tendsto_sum_list`, `integral_sum_list`: the limit and the integral of a sum over a list;
* `tendsto_one`: a limit in two variables gives the limit in the first one.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.DimReg

theorem measurable_pathShiftOn (S : Finset (Fin 4)) : Measurable (pathShiftOn S) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold pathShiftOn
  by_cases h : i ∈ S
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

theorem abs_pathShiftOn_le (S : Finset (Fin 4)) (q : Fin 4 → Fin 3 → ℝ) (i : Fin 4) :
    |pathShiftOn S q i| ≤ 1 / 2 := by
  have h0 : 0 ≤ √(∑ b, q i b ^ 2) := Real.sqrt_nonneg _
  unfold pathShiftOn
  dsimp only
  split_ifs
  · rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  · norm_num

/-- The scalar products are symmetric. -/
theorem gramAt_symm (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (j : Fin 4) (x : Point) (a b : Fin 5) :
    gramAt σ j x a b = gramAt σ j x b a := Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The square of the external momentum is `-1`. -/
theorem gramAt_ext (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (j : Fin 4) (x : Point) :
    gramAt σ j x 4 4 = -1 := by
  have h : momAt σ j x 4 = ![-Complex.I, 0, 0, 0, 0] :=
    Fin.snoc_last (α := fun _ => Fin 5 → ℂ) _ _
  simp [gramAt, h, Fin.sum_univ_five]

/-- The scalar products are continuous in the additional component. -/
theorem continuous_gramAt (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (j : Fin 4) (k : Fin 4 → Fin 4 → ℝ)
    (a b : Fin 5) : Continuous fun t : ℝ => gramAt σ j (k, t) a b := by
  have hp (a μ : Fin 5) : Continuous fun t : ℝ => momAt σ j (k, t) a μ := by
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [momAt_ext]
      exact continuous_const
    · refine Fin.lastCases ?_ (fun μ => Fin.cases ?_ (fun b => ?_) μ) μ
      · simp only [momAt_last]
        split_ifs
        · fun_prop
        · fun_prop
      · simp only [show Fin.castSucc (0 : Fin 4) = 0 from rfl, momAt_zero, energy]
        fun_prop
      · simp only [momAt_succ]
        fun_prop
  unfold gramAt
  fun_prop

/-- A line is continuous in the additional component and in a parameter of the mass. -/
theorem continuous_lineAt {K : ℕ} {E : ℝ → GaussForm 4 K} (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ)
    (j : Fin 4) (k : Fin 4 → Fin 4 → ℝ) (h : Fin K) (hB : ∀ m, (E m).B h = (E 0).B h)
    (hm : Continuous fun m => (E m).m h) :
    Continuous fun p : ℝ × ℝ => (E p.1).lineAt (gramAt σ j (k, p.2)) h := by
  have hG (a b : Fin 5) : Continuous fun p : ℝ × ℝ => gramAt σ j (k, p.2) a b :=
    (continuous_gramAt σ j k a b).comp continuous_snd
  have hm' : Continuous fun p : ℝ × ℝ => (((E p.1).m h : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hm.comp continuous_fst)
  unfold GaussForm.lineAt
  simp only [hB]
  exact (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (hG a b)).add hm'

/-- The limit of a sum over a list. -/
theorem tendsto_sum_list {ι α : Type*} {l : Filter ι} (L : List α) {f : α → ι → ℂ} {a : α → ℂ}
    (h : ∀ x ∈ L, Tendsto (f x) l (𝓝 (a x))) :
    Tendsto (fun z => (L.map fun x => f x z).sum) l (𝓝 (L.map a).sum) := by
  induction L with
  | nil => simp [tendsto_const_nhds]
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

/-- The integral of a sum over a list. -/
theorem integral_sum_list {α X : Type*} [MeasurableSpace X] {μ : Measure X} (L : List α)
    {f : α → X → ℂ} (h : ∀ x ∈ L, Integrable (f x) μ) :
    Integrable (fun k => (L.map fun x => f x k).sum) μ ∧
      ∫ k, (L.map fun x => f x k).sum ∂μ = (L.map fun x => ∫ k, f x k ∂μ).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(h x (by simp)).add h1, by rw [integral_add (h x (by simp)) h1, h2]⟩

/-- A limit in two variables gives the limit in the first one. -/
theorem tendsto_one {f : ℝ → ℝ → ℂ} {l : Filter ℝ} {a : ℝ} {y : ℂ}
    (h : Tendsto (fun z : ℝ × ℝ => f z.1 z.2) (l ×ˢ 𝓝 a) (𝓝 y)) :
    Tendsto (fun d => f d a) l (𝓝 y) :=
  h.comp (tendsto_id.prodMk tendsto_const_nhds)

end QED.DimReg

end
