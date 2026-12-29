/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Dual
public import QED.FourLoop.GroupV.SoftLimit.Strip
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A half with one soft crossing photon

A crossing photon with the small scale `τ` and the index `μ` can be deleted from a half, up to one
more factor `τ`. The half is then multiplied by `p_μ / (τ p · κ)`. Here `p` is the external
momentum, and `τ κ` is the momentum of the photon.

* `GammaRep.hasSoftPhotonBound`: the bound `GammaRep.HasSoftPhotonBound`.

The vertex `(p · κ) γ_μ` is the sum of the transverse vertex `(p · κ) γ_μ - p_μ slash κ` and of
`p_μ slash κ` (`transverseVertex_eq_sub`). The first part is small by `GammaRep.HasTransverseBound`.
The second part is a contraction with the momentum, and by `GammaRep.HasWardIdentity` it removes the
photon. The factors `p · κ` and `p_μ` are dual numbers that commute with all matrices. A half is
linear in the matrix of the photon with such coefficients (`halfSeries_update_sub`), because all
half words are integrable.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅]

/-- One real vector for each photon of `U`. -/
private abbrev LoopSample (D : ℕ) (U : Finset Photon) := U → Fin D → ℝ

/-- The vectors `y` for the photons of `U` and `x` for the others. -/
private def insertSample (U : Finset Photon) (x : MomentumSample D) (y : LoopSample D U) :
    MomentumSample D :=
  fun i => if h : i ∈ U then y ⟨i, h⟩ else x i

/-- The photons that are open behind the position `e`. -/
private def openPhotons (w : List Photon) (e : Fin w.length) : Finset Photon :=
  Finset.univ.filter fun i => (w.take (e.val + 1)).count i = 1

/-- The sum of the momenta of the photons in `s`. -/
private def openMomentum (u : Times) (z : MomentumSample D) (s : Finset Photon) : Momentum D :=
  ∑ i ∈ s, scaledMomentum (u i) (z i)

/-- The height of this sum. -/
private def openHeight (u : Times) (s : Finset Photon) : ℝ :=
  ∑ i ∈ s, u i / 16

/-- The aspect of a photon. -/
private def photonAspect (z : Fin D → ℝ) : ℝ := aspect (scaledMomentum 1 z)

/-- The aspect of a photon is at least one. -/
private theorem one_le_photonAspect (z : Fin D → ℝ) : 1 ≤ photonAspect z := by
  have hh := (height_add_scaledMomentum D 1 z one_pos).2.1.1
  exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hh.le)

/-- A sum of photon momenta adds the heights, and its aspect is at most the product of the
aspects. -/
private theorem openMomentum_bounds (u : Times) (hu : ∀ i, 0 < u i)
    (z : MomentumSample D) (s : Finset Photon) :
    IsInStripOrZero (openHeight u s) (openMomentum u z s) ∧
      height (openMomentum u z s) = openHeight u s ∧
      aspect (openMomentum u z s) ≤ ∏ i ∈ s, photonAspect (z i) := by
  induction s using Finset.induction_on with
  | empty => simp [openMomentum, openHeight, IsInStripOrZero, height, aspect]
  | @insert i s hi ih =>
    obtain ⟨hstrip, hht, hasp⟩ := ih
    have hopen : 0 ≤ openHeight u s :=
      Finset.sum_nonneg fun k _ => div_nonneg (hu k).le (by norm_num)
    have hs := (height_add_scaledMomentum D (u i) (z i) (hu i)).2.2.2 _ _ hopen hstrip
    simp only [openHeight, openMomentum, Finset.sum_insert hi, Finset.prod_insert hi]
    rw [add_comm (u i / 16), add_comm (scaledMomentum (u i) (z i)), mul_comm (photonAspect (z i))]
    exact ⟨Or.inr hs.2.2.1, hs.2.2.2.1.trans (congrArg (· + u i / 16) hht),
      hs.2.2.2.2.trans
        (mul_le_mul_of_nonneg_right hasp (zero_le_one.trans (one_le_photonAspect (z i))))⟩

/-- The heights of all four photons together are at most one. -/
private theorem openHeight_le_one {u : Times} (hu : u ∈ unitScales) (s : Finset Photon) :
    openHeight u s ≤ 1 := by
  have hcard : s.card ≤ 4 := (Finset.card_le_univ s).trans (by simp)
  calc
    openHeight u s ≤ ∑ _i ∈ s, (1 : ℝ) / 16 :=
      Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ((hu.1 i).2) (by norm_num)
    _ = (s.card : ℝ) * (1 / 16) := by simp
    _ ≤ 1 := by
      have hc : (s.card : ℝ) ≤ 4 := by exact_mod_cast hcard
      linarith

/-- The sum of the momenta of at least one photon is in the strip, and its height does not depend on
the real parts. -/
private theorem openMomentum_mem_strip {u : Times} (hu : u ∈ unitScales)
    (s : Finset Photon) (hs : s.Nonempty) (z : MomentumSample D) :
    IsInStrip 1 (openMomentum u z s) ∧ height (openMomentum u z s) = openHeight u s ∧
      0 < openHeight u s ∧ aspect (openMomentum u z s) ≤ ∏ i ∈ s, photonAspect (z i) := by
  have hpos (i : Photon) : 0 < u i := hu.2 i (Set.mem_univ i)
  have hh : 0 < openHeight u s :=
    Finset.sum_pos (fun i _ => div_pos (hpos i) (by norm_num)) hs
  obtain ⟨hstrip, hheight, hasp⟩ := openMomentum_bounds u hpos z s
  refine ⟨?_, hheight, hh, hasp⟩
  rcases hstrip with hz | hstrip
  · rw [hz, show height (0 : Momentum D) = 0 by simp [height]] at hheight
    exact (hh.ne' hheight.symm).elim
  · exact ⟨hstrip.1, hstrip.2.1.trans (openHeight_le_one hu s), hstrip.2.2⟩

/-- A continuous function of all momenta with a bound by a power of the aspects. -/
private def PolynomiallyBounded (f : MomentumSample D → 𝔅) : Prop :=
  Continuous f ∧ ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ z, ‖f z‖ ≤ C * ∏ i : Photon, photonAspect (z i) ^ N

/-- A constant has such a bound. -/
private theorem polynomiallyBounded_const (a : 𝔅) :
    PolynomiallyBounded (fun _ : MomentumSample D => a) :=
  ⟨continuous_const, ‖a‖, 0, norm_nonneg _, fun _ => by simp⟩

/-- The bounds pass to a product. -/
private theorem polynomiallyBounded_mul {f g : MomentumSample D → 𝔅}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun z => f z * g z) := by
  obtain ⟨hf, C, m, hC, hm⟩ := hf
  obtain ⟨hg, C', n, hC', hn⟩ := hg
  refine ⟨hf.mul hg, C * C', m + n, mul_nonneg hC hC', fun z => ?_⟩
  calc
    ‖f z * g z‖ ≤ ‖f z‖ * ‖g z‖ := norm_mul_le _ _
    _ ≤ (C * ∏ i : Photon, photonAspect (z i) ^ m) *
        (C' * ∏ i : Photon, photonAspect (z i) ^ n) :=
      mul_le_mul (hm z) (hn z) (norm_nonneg _) ((norm_nonneg _).trans (hm z))
    _ = _ := by simp only [pow_add, Finset.prod_mul_distrib]; ring

/-- The bounds pass to a power. -/
private theorem polynomiallyBounded_pow {f : MomentumSample D → 𝔅} (hf : PolynomiallyBounded f)
    (n : ℕ) : PolynomiallyBounded (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (polynomiallyBounded_const (D := D) (1 : 𝔅))
  | succ n ih => simpa only [pow_succ] using polynomiallyBounded_mul ih hf

/-- The bounds pass to an ordered product. -/
private theorem polynomiallyBounded_listProd {E : Type} (F : E → MomentumSample D → 𝔅) (l : List E)
    (hF : ∀ e ∈ l, PolynomiallyBounded (F e)) :
    PolynomiallyBounded (fun z => (l.map fun e => F e z).prod) := by
  induction l with
  | nil => exact polynomiallyBounded_const 1
  | cons e l ih =>
    simpa only [List.map_cons, List.prod_cons] using
      polynomiallyBounded_mul (hF e List.mem_cons_self)
        (ih fun e' he' => hF e' (List.mem_cons_of_mem _ he'))

section Kernels

variable [NormedAlgebra ℂ 𝔅]

/-- The matrix at the position `e`: a gamma matrix for an integrated photon, `v` for a crossing
photon. -/
private def vertexMatrix (T : LineAlgebra D 𝔅) (v : Photon → 𝔅) (U : Finset Photon)
    (w : List Photon) (r : U → Fin D) (e : Fin w.length) : 𝔅 :=
  if h : w.get e ∈ U then T.gamma (r ⟨_, h⟩) else v (w.get e)

/-- The line behind the position `e`, with its mass insertions. -/
private def linePower (T : LineAlgebra D 𝔅) (u : Times) (w : List Photon)
    (a : Fin w.length → Fin 5) (e : Fin w.length) (z : MomentumSample D) : 𝔅 :=
  T.line (openMomentum u z (openPhotons w e)) ^ ((a e).val + 1)

/-- The matrix of a half word, the outer end last. -/
private def halfProduct (T : LineAlgebra D 𝔅) (u : Times) (v : Photon → 𝔅) (U : Finset Photon)
    (w : List Photon) (a : Fin w.length → Fin 5) (r : U → Fin D) (z : MomentumSample D) : 𝔅 :=
  ((List.finRange w.length).reverse.map fun e =>
    linePower T u w a e z * vertexMatrix T v U w r e).prod

/-- The weights of the integrated photons. -/
private def densityProduct (t u : Times) (U : Finset Photon) (y : LoopSample D U) : ℂ :=
  ∏ i : U, photonDensity ⟨u i, t i⟩ (y i)

/-- The integrand of a half word. -/
private def halfIntegrand (T : LineAlgebra D 𝔅) (t u : Times) (x : MomentumSample D)
    (v : Photon → 𝔅) (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5)
    (y : LoopSample D U) : 𝔅 :=
  densityProduct t u U y • ∑ r : U → Fin D, halfProduct T u v U w a r (insertSample U x y)

/-- The integral of a half word in terms of its integrand. -/
private theorem halfWordIntegral_eq_integral (T : LineAlgebra D 𝔅) (t u : Times)
    (x : MomentumSample D) (v : Photon → 𝔅) (U : Finset Photon) (w : List Photon)
    (a : Fin w.length → Fin 5) :
    halfWordIntegral T t u x v U w a = ∫ y : LoopSample D U, halfIntegrand T t u x v U w a y := by
  simp only [halfWordIntegral, halfIntegrand, densityProduct, halfProduct, List.map_reverse,
    List.ofFn_eq_map, linePower, vertexMatrix, openMomentum, openPhotons, Finset.sum_filter,
      insertSample]

/-- A line with an open photon is bounded by the aspects. -/
private theorem polynomiallyBounded_line (T : LineAlgebra D 𝔅) [CompleteSpace 𝔅] (hT : T.IsRegular)
    {u : Times} (hu : u ∈ unitScales) (s : Finset Photon) (hs : s.Nonempty) :
    PolynomiallyBounded (fun z => T.line (openMomentum u z s)) := by
  obtain ⟨C, hC, hb⟩ := (T.line_bounds hT).2.2
  have facts (z : MomentumSample D) := openMomentum_mem_strip hu s hs z
  have hcont : Continuous (fun z : MomentumSample D => openMomentum u z s) := by
    apply continuous_finsetSum
    intro i _
    have hm : Continuous (scaledMomentum (D := D) (u i)) := by unfold scaledMomentum; fun_prop
    exact hm.comp (continuous_apply i)
  refine ⟨(T.line_bounds hT).1.comp_continuous hcont (fun z => (facts z).1),
    C / openHeight u s, 1, div_nonneg hC.le (facts 0).2.2.1.le, fun z => ?_⟩
  obtain ⟨hstrip, hht, hh, hasp⟩ := facts z
  have hp : (∏ i ∈ s, photonAspect (z i)) ≤ ∏ i : Photon, photonAspect (z i) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ s)
      (fun i _ => zero_le_one.trans (one_le_photonAspect (z i)))
      (fun i _ _ => one_le_photonAspect (z i))
  simp only [pow_one, div_mul_eq_mul_div]
  apply (le_div_iff₀ hh).2
  rw [← hht]
  exact (hb _ hstrip 0).1.trans (mul_le_mul_of_nonneg_left (hasp.trans hp) hC.le)

/-- The matrix of a half word is bounded by the aspects. -/
private theorem polynomiallyBounded_halfProduct (T : LineAlgebra D 𝔅) [CompleteSpace 𝔅]
    (hT : T.IsRegular) {u : Times} (hu : u ∈ unitScales) (v : Photon → 𝔅) (U : Finset Photon)
    (w : List Photon) (hw : ∀ e : Fin w.length, (openPhotons w e).Nonempty)
    (a : Fin w.length → Fin 5) (r : U → Fin D) :
    PolynomiallyBounded (halfProduct T u v U w a r) := by
  apply polynomiallyBounded_listProd
  intro e _
  exact polynomiallyBounded_mul
    (polynomiallyBounded_pow (polynomiallyBounded_line T hT hu _ (hw e)) ((a e).val + 1))
    (polynomiallyBounded_const (vertexMatrix T v U w r e))

omit [NeZero D] in
/-- The vectors of all photons depend continuously on those of the integrated photons. -/
private theorem continuous_insertSample (U : Finset Photon) (x : MomentumSample D) :
    Continuous (insertSample U x) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ U
  · simpa only [insertSample, hi, dite_true] using
      (continuous_apply (⟨i, hi⟩ : U) :
        Continuous (fun y : LoopSample D U => y ⟨i, hi⟩))
  · simpa only [insertSample, hi, dite_false] using
      (continuous_const : Continuous (fun _ : LoopSample D U => x i))

/-- The product of the aspects is at most a fixed factor times one factor for each integrated
photon. -/
private theorem prod_photonAspect_insertSample_le (U : Finset Photon) (x : MomentumSample D)
    (y : LoopSample D U) (N : ℕ) :
    (∏ i : Photon, photonAspect (insertSample U x y i) ^ N) ≤
      (∏ i : Photon, photonAspect (x i) ^ N) * ∏ i : U, photonAspect (y i) ^ N := by
  let p : Photon → ℝ := fun i => if h : i ∈ U then photonAspect (y ⟨i, h⟩) ^ N else 1
  have hp : (∏ i : Photon, p i) = ∏ i : U, photonAspect (y i) ^ N := by
    rw [← Finset.prod_subset (Finset.subset_univ U) (fun i _ hi => by simp [p, hi])]
    rw [← Finset.prod_attach]
    change (∏ i : U, p i) = _
    simp [p]
  have hge (z : Fin D → ℝ) : 1 ≤ photonAspect z ^ N :=
    one_le_pow₀ (one_le_photonAspect z)
  rw [← hp, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => zero_le_one.trans (hge _)
  · intro i _
    by_cases hi : i ∈ U
    · simp only [insertSample, hi, dite_true, p]
      simpa using mul_le_mul_of_nonneg_right (hge (x i))
        (zero_le_one.trans (hge (y ⟨i, hi⟩)))
    · simp [insertSample, p, hi]

/-- The Gaussian weights have all moments, so a function with a bound by the aspects is
integrable. -/
private theorem integrable_densityProduct_smul {t u : Times} (htime : t ∈ orth Photon)
    (hu : u ∈ unitScales) (U : Finset Photon) (x : MomentumSample D) {f : MomentumSample D → 𝔅}
    (hf : PolynomiallyBounded f) :
    Integrable (fun y : LoopSample D U => densityProduct t u U y • f (insertSample U x y)) := by
  obtain ⟨hf, C, N, hC, hN⟩ := hf
  have hok (i : Photon) : (⟨u i, t i⟩ : ScaledPhoton).IsAdmissible :=
    ⟨hu.2 i (Set.mem_univ i), (hu.1 i).2, htime i (Set.mem_univ i)⟩
  let p : U → (Fin D → ℝ) → ℝ := fun i z => ‖photonDensity ⟨u i, t i⟩ z‖ * photonAspect z ^ N
  have hp (i : U) : Integrable (p i) := by
    obtain ⟨_, hd, hm⟩ := integrable_photonDensity_mul_aspect_pow D _ (hok i)
    simpa only [p, photonAspect, hd, mul_assoc] using (hm N).const_mul (u i ^ 2)
  have hprod : Integrable (fun y : LoopSample D U => ∏ i, p i (y i)) :=
    Integrable.fintype_prod hp
  refine (hprod.const_mul (C * ∏ i : Photon, photonAspect (x i) ^ N)).mono' ?_ ?_
  · have hd : Continuous (densityProduct (D := D) t u U) :=
      continuous_finsetProd _ fun i _ => (integrable_photonDensity_mul_aspect_pow D _
        (hok i)).1.comp (continuous_apply i)
    exact (hd.smul (hf.comp (continuous_insertSample U x))).aestronglyMeasurable
  · filter_upwards [] with y
    rw [norm_smul]
    calc
      _ ≤ ‖densityProduct t u U y‖ * (C * ∏ i : Photon, photonAspect (insertSample U x y i) ^ N) :=
        mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _)
      _ ≤ ‖densityProduct t u U y‖ *
          (C * ((∏ i : Photon, photonAspect (x i) ^ N) * ∏ i : U, photonAspect (y i) ^ N)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (prod_photonAspect_insertSample_le U x y N) hC) (norm_nonneg _)
      _ = _ := by simp only [densityProduct, norm_prod, p, Finset.prod_mul_distrib]; ring

/-- The integrand of a half word is integrable. -/
private theorem integrable_halfIntegrand (T : LineAlgebra D 𝔅) [CompleteSpace 𝔅] (hT : T.IsRegular)
    {t u : Times} (htime : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D)
    (v : Photon → 𝔅) (U : Finset Photon) (w : List Photon)
    (hw : ∀ e : Fin w.length, (openPhotons w e).Nonempty) (a : Fin w.length → Fin 5) :
    Integrable (halfIntegrand T t u x v U w a) := by
  change Integrable (fun y : LoopSample D U => halfIntegrand T t u x v U w a y)
  simp only [halfIntegrand, Finset.smul_sum]
  exact integrable_finsetSum _ fun r _ => integrable_densityProduct_smul htime hu U x
    (polynomiallyBounded_halfProduct T hT hu v U w hw a r)

/-- A half word has each crossing photon once, and an open photon behind each position. -/
private theorem halfWords_count_and_open {Z U : Finset Photon}
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) :
    (∀ i ∈ Z, (List.ofFn f).count i = 1) ∧
      ∀ e : Fin (List.ofFn f).length, (openPhotons (List.ofFn f) e).Nonempty := by
  have h := (Finset.mem_filter.mp hf).2
  refine ⟨h.2.1, fun e => ?_⟩
  obtain ⟨i, _, hi⟩ := h.2.2.2 (e.val + 1) (by omega) (by omega)
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

omit [NormedAlgebra ℂ 𝔅] in
/-- An ordered product that contains a matrix `b` once has the form `L * b * R`. -/
private theorem exists_factor_of_count_eq_one {E : Type} (positions : List E) (label : E → Photon)
    (i : Photon) (line matrix : E → 𝔅) (hcount : (positions.map label).count i = 1) :
    ∃ L R : 𝔅, ∀ b,
      (positions.map fun e => line e * (if label e = i then b else matrix e)).prod = L * b * R := by
  induction positions with
  | nil => simp at hcount
  | cons e rest ih =>
    by_cases he : label e = i
    · have hnone : i ∉ rest.map label := by
        apply List.count_eq_zero.mp
        simp only [List.map_cons, he, List.count_cons_self] at hcount
        omega
      have hfixed (b : 𝔅) :
          (rest.map fun k => line k * (if label k = i then b else matrix k)) =
            rest.map (fun k => line k * matrix k) := by
        apply List.map_congr_left
        intro k hk
        have hne : label k ≠ i := fun h => hnone (List.mem_map.mpr ⟨k, hk, h⟩)
        rw [ite_eq_right hne]
      exact ⟨line e, (rest.map fun k => line k * matrix k).prod, fun b => by
        simp only [List.map_cons, List.prod_cons, ite_eq_left he, hfixed b]⟩
    · obtain ⟨L, R, hLR⟩ := ih (by
        simpa only [List.map_cons, List.count_cons_of_ne he] using hcount)
      exact ⟨line e * matrix e * L, R, fun b => by
        simp only [List.map_cons, List.prod_cons, ite_eq_right he, hLR, mul_assoc]⟩

omit [NormedAlgebra ℂ 𝔅] in
/-- The matrix of a crossing photon occurs once in a half word. -/
private theorem exists_factor_halfProduct (T : LineAlgebra D 𝔅) (u : Times) (v : Photon → 𝔅)
    (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5) (r : U → Fin D)
    (z : MomentumSample D) (i : Photon) (hi : i ∉ U) (hcount : w.count i = 1) :
    ∃ L R : 𝔅, ∀ b, halfProduct T u (Function.update v i b) U w a r z = L * b * R := by
  have hpositions : (((List.finRange w.length).reverse).map w.get).count i = 1 := by
    simpa only [List.map_reverse, ← List.ofFn_eq_map, List.ofFn_get, List.count_reverse] using
      hcount
  obtain ⟨L, R, hLR⟩ := exists_factor_of_count_eq_one _ w.get i
    (fun e => linePower T u w a e z) (vertexMatrix T v U w r) hpositions
  refine ⟨L, R, fun b => ?_⟩
  rw [← hLR]
  unfold halfProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro e _
  by_cases he : w.get e = i
  · simp only [vertexMatrix, he, hi, dite_false, Function.update_self, ite_true]
  · simp only [vertexMatrix, ite_eq_right he, Function.update_of_ne he]

omit [NormedAlgebra ℂ 𝔅] in
/-- A half word is linear in the matrix of a crossing photon, with coefficients that commute with
all matrices. -/
private theorem halfProduct_update_sub (T : LineAlgebra D 𝔅) (u : Times) (v : Photon → 𝔅)
    (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5) (r : U → Fin D)
    (z : MomentumSample D) (i : Photon) (hi : i ∉ U) (hcount : w.count i = 1) {p q : 𝔅}
    (hp : ∀ a : 𝔅, Commute p a) (hq : ∀ a : 𝔅, Commute q a) (b c : 𝔅) :
    halfProduct T u (Function.update v i (p * b - q * c)) U w a r z =
      p * halfProduct T u (Function.update v i b) U w a r z -
        q * halfProduct T u (Function.update v i c) U w a r z := by
  obtain ⟨L, R, hLR⟩ := exists_factor_halfProduct T u v U w a r z i hi hcount
  have pushLeft (p b : 𝔅) (h : Commute p L) : L * (p * b) * R = p * (L * b * R) := by
    calc
      L * (p * b) * R = L * p * b * R := by rw [mul_assoc L p b]
      _ = _ := by rw [← h.eq]; simp only [mul_assoc]
  simp only [hLR, mul_sub, sub_mul, pushLeft p b (hp L), pushLeft q c (hq L)]

/-- The same after the integration. -/
private theorem halfWordIntegral_update_sub (T : LineAlgebra D 𝔅) [CompleteSpace 𝔅]
    (hT : T.IsRegular) {t u : Times} (htime : t ∈ orth Photon) (hu : u ∈ unitScales)
    (x : MomentumSample D) (v : Photon → 𝔅) (U : Finset Photon) (w : List Photon)
    (a : Fin w.length → Fin 5) (hw : ∀ e : Fin w.length, (openPhotons w e).Nonempty) (i : Photon)
    (hi : i ∉ U) (hcount : w.count i = 1) {p q : 𝔅} (hp : ∀ a : 𝔅, Commute p a)
    (hq : ∀ a : 𝔅, Commute q a) (b c : 𝔅) :
    halfWordIntegral T t u x (Function.update v i (p * b - q * c)) U w a =
      p * halfWordIntegral T t u x (Function.update v i b) U w a -
        q * halfWordIntegral T t u x (Function.update v i c) U w a := by
  have hb := integrable_halfIntegrand T hT htime hu x (Function.update v i b) U w hw a
  have hc := integrable_halfIntegrand T hT htime hu x (Function.update v i c) U w hw a
  simp only [halfWordIntegral_eq_integral]
  rw [← integral_const_mul_of_integrable hb, ← integral_const_mul_of_integrable hc,
    ← integral_sub (hb.const_mul p) (hc.const_mul q)]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [halfIntegrand, halfProduct_update_sub T u v U w a _ _ i hi hcount hp hq b c,
    Finset.sum_sub_distrib, ← Finset.mul_sum, smul_sub, mul_smul_comm]

/-- The same for the sum of all half words. -/
private theorem halfSeries_update_sub (T : LineAlgebra D 𝔅) [CompleteSpace 𝔅] (hT : T.IsRegular)
    {t u : Times} (htime : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D)
    (Z B : Finset Photon) (hdis : Disjoint Z B) (v : Photon → 𝔅) (i : Photon) (hi : i ∈ Z)
    {p q : 𝔅} (hp : ∀ a : 𝔅, Commute p a) (hq : ∀ a : 𝔅, Commute q a) (b c : 𝔅) :
    halfSeries T t u x Z B (Function.update v i (p * b - q * c)) =
      p * halfSeries T t u x Z B (Function.update v i b) -
        q * halfSeries T t u x Z B (Function.update v i c) := by
  simp only [halfSeries, ite_eq_right (Finset.ne_empty_of_mem hi), Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U hU => ?_
  refine Finset.sum_congr rfl fun f hf => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have hnU : i ∉ U := fun h => Finset.disjoint_left.mp hdis hi (Finset.mem_powerset.mp hU h)
  obtain ⟨hcount, hw⟩ := halfWords_count_and_open hf
  split_ifs
  · rw [halfWordIntegral_update_sub T hT htime hu x v U _ a hw i hnU (hcount i hi) hp hq b c]
    simp only [smul_sub, mul_smul_comm]
  · simp

end Kernels

section DualNumbers

variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- A dual number that is a multiple of the unit in both components. -/
private def centralDual (a b : ℂ) : Dual 𝔄 :=
  .inl (a • 1) + .inr (b • 1)

/-- It commutes with all matrices. -/
private theorem centralDual_commute (a b : ℂ) (z : Dual 𝔄) : Commute (centralDual a b) z := by
  show centralDual a b * z = z * centralDual a b
  apply TrivSqZeroExt.ext <;> simp [centralDual, smul_eq_mul, add_comm]

/-- A number on the left factor can be taken out of the product. -/
private theorem dual_smul_mul (c : ℂ) (a b : Dual 𝔄) : (c • a) * b = c • (a * b) := by
  apply TrivSqZeroExt.ext <;> simp [smul_eq_mul, smul_add]

/-- A number on the right factor can be taken out of the product. -/
private theorem dual_mul_smul (c : ℂ) (a b : Dual 𝔄) : a * (c • b) = c • (a * b) := by
  apply TrivSqZeroExt.ext <;> simp [smul_eq_mul, smul_add]

/-- The transverse vertex is a difference of a gamma matrix and a slashed momentum, with
coefficients that commute with all matrices. -/
private theorem transverseVertex_eq_sub (R : GammaRep D 𝔄) (j μ : Fin D) (κ : Momentum D) :
    transverseVertex R j μ κ =
      centralDual (Complex.I * κ 0) (κ j) * .inl (R.gamma μ) -
        centralDual (if μ = 0 then Complex.I else 0) (if μ = j then 1 else 0) *
          .inl (R.slash κ) := by
  by_cases hj : μ = j <;> apply TrivSqZeroExt.ext <;>
    simp [transverseVertex, centralDual, hj, smul_eq_mul]

/-- The slashed momentum of a photon is its scale times the slashed momentum for the scale one. -/
private theorem dualLines_slash_scaledMomentum (R : GammaRep D 𝔄) (j : Fin D) (τ : ℝ)
    (x : Fin D → ℝ) :
    (R.dualLines j).slash (scaledMomentum τ x) = (τ : ℂ) •
      (.inl (R.slash (scaledMomentum 1 x)) : Dual 𝔄) := by
  simp only [LineAlgebra.slash, GammaRep.dualLines, GammaRep.slash, TrivSqZeroExt.inl_sum,
    Finset.smul_sum, TrivSqZeroExt.inl_smul, smul_smul, scaledMomentum, Complex.ofReal_one, one_mul]

/-- The scales of the soft limit are in `(0, 1]`. -/
private theorem softScales_mem_unitScales (S : Finset Photon) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    softScales S τ ∈ unitScales := by
  have h (i : Photon) : 0 < softScales S τ i ∧ softScales S τ i ≤ 1 := by
    by_cases hi : i ∈ S
    · simpa only [softScales, ite_eq_left hi] using And.intro hτ.1 hτ.2
    · simp [softScales, hi]
  exact ⟨fun i => ⟨(h i).1.le, (h i).2⟩, fun i _ => (h i).1⟩

end DualNumbers

/-- **One soft crossing photon** is deleted from a half, up to its scale. -/
theorem GammaRep.hasSoftPhotonBound {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]
    [FiniteDimensional ℂ 𝔄] (hD : Even D) (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0)
    (ht : R.HasTransverseBound j) (hw : R.HasWardIdentity j) : R.HasSoftPhotonBound j := by
  intro t htime
  have _ : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  have hreg : (R.dualLines j).IsRegular := (R.isRegular_lines hD).2 j hj
  obtain ⟨C, N, hC, hbound⟩ := ht t htime
  refine ⟨C, N, hC, fun S τ hτ x Z B hdis i hi μ v => ?_⟩
  obtain ⟨hiZ, hiS⟩ := Finset.mem_inter.mp hi
  let T := R.dualLines j
  let u := softScales S τ
  let κ := scaledMomentum 1 (x i)
  let pκ : Dual 𝔄 := centralDual (Complex.I * κ 0) (κ j)
  let pμ : Dual 𝔄 := centralDual (if μ = 0 then Complex.I else 0) (if μ = j then 1 else 0)
  let c : ℂ := (τ : ℂ)⁻¹
  have hu : u ∈ unitScales := softScales_mem_unitScales S hτ
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.1.ne'
  have hsl : T.slash (scaledMomentum (u i) (x i)) = (τ : ℂ) • (.inl (R.slash κ) : Dual 𝔄) := by
    simpa only [u, softScales, ite_eq_left hiS] using dualLines_slash_scaledMomentum R j τ (x i)
  have hscaled : (c • pμ) * T.slash (scaledMomentum (u i) (x i)) = pμ * .inl (R.slash κ) := by
    rw [hsl, dual_smul_mul, dual_mul_smul, smul_smul]
    simp [c, hτc]
  have hsplit : transverseVertex R j μ κ =
      pκ * .inl (R.gamma μ) - (c • pμ) * T.slash (scaledMomentum (u i) (x i)) := by
    rw [hscaled]
    exact transverseVertex_eq_sub R j μ κ
  have hp (z : Dual 𝔄) : Commute pκ z := centralDual_commute _ _ z
  have hq (z : Dual 𝔄) : Commute (c • pμ) z := by
    have hm : Commute pμ z := centralDual_commute _ _ z
    show (c • pμ) * z = z * (c • pμ)
    rw [dual_smul_mul, dual_mul_smul, hm.eq]
  have hlinear := halfSeries_update_sub T hreg htime hu x Z B hdis v i hiZ hp hq
    (.inl (R.gamma μ)) (T.slash (scaledMomentum (u i) (x i)))
  have hward : halfSeries T t u x Z B (Function.update v i (T.slash (scaledMomentum (u i) (x i)))) *
      T.shellProj =
      halfSeries T t u x (Z.erase i) B v * T.shellProj :=
    hw t htime u hu x Z B hdis i hiZ v
  have hid : halfSeries T t u x Z B (Function.update v i (transverseVertex R j μ κ)) * T.shellProj =
      pκ * (halfSeries T t u x Z B (Function.update v i (.inl (R.gamma μ))) * T.shellProj) -
        c • (pμ * (halfSeries T t u x (Z.erase i) B v * T.shellProj)) := by
    rw [hsplit, hlinear]
    simp only [sub_mul, mul_assoc, dual_smul_mul, hward]
  change ‖pκ * (halfSeries T t u x Z B (Function.update v i (.inl (R.gamma μ))) * T.shellProj) -
      c • (pμ * (halfSeries T t u x (Z.erase i) B v * T.shellProj))‖ * (∏ l ∈ Z, u l) ≤ _
  rw [← hid]
  exact hbound S τ hτ x Z B hdis i hi μ v

end

end QED.FourLoop.GroupV.SoftLimit
