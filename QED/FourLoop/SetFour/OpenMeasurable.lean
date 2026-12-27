/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhoton
import QED.FourLoop.SetOneD.ElectronMassOne
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Group IV(c): measurability of the integrand

* `waveOne_measurable`: the density of the charge counterterm;
* `massOne_measurable`: the density of the mass shift, on the positive axis;
* `chordLine_measurable`: the line with one inner photon, jointly in the photon parameter and the
  two loop photons;
* `radLine_measurable`: the renormalized line, on the domain of integration, and
  `radLine_slice_measurable` at fixed photons;
* `loopTensor_measurable`: the closed loop, jointly in the two photons;
* `contraction_measurable`, `density_measurable`, `densityReg_measurable`: the integrands.

The mass shift is defined by a table of polynomials, and only its values on the positive axis are
used. So the statements that contain it are statements on the domain of integration.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.OpenPhoton

variable {α : Type*} [MeasurableSpace α]

/-! ### Matrices, entry by entry -/

/-- All entries of a matrix are measurable functions of a parameter. -/
def MatM (A : α → Mat) : Prop := ∀ i j, Measurable fun x => A x i j

namespace MatM

theorem const (A : Mat) : MatM fun _ : α => A := fun _ _ => measurable_const

variable {A B : α → Mat}

theorem mul (hA : MatM A) (hB : MatM B) : MatM fun x => A x * B x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun l _ => (hA i l).mul (hB l j)

theorem smul {c : α → ℂ} (hc : Measurable c) (hA : MatM A) : MatM fun x => c x • A x :=
  fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact hc.mul (hA i j)

theorem sub (hA : MatM A) (hB : MatM B) : MatM fun x => A x - B x :=
  fun i j => by
    simp only [Matrix.sub_apply]
    exact (hA i j).sub (hB i j)

theorem sum {ι : Type*} (s : Finset ι) {A : ι → α → Mat} (hA : ∀ i ∈ s, MatM (A i)) :
    MatM fun x => ∑ i ∈ s, A i x := fun i j => by
  simp only [Matrix.sum_apply]
  exact Finset.measurable_fun_sum _ fun l hl => hA l hl i j

theorem trace (hA : MatM A) : Measurable fun x => Matrix.trace (A x) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.measurable_fun_sum _ fun l _ => hA l l

theorem comp {β : Type*} [MeasurableSpace β] (hA : MatM A) {g : β → α} (hg : Measurable g) :
    MatM fun x => A (g x) := fun i j => (hA i j).comp hg

/-- Measurable matrices with one of them replaced. -/
theorem update {n : ℕ} {S : α → Fin n → Mat} (hS : ∀ i, MatM fun x => S x i) (hA : MatM A)
    (j i : Fin n) : MatM fun x => Function.update (S x) j (A x) i := by
  by_cases h : i = j
  · subst h; simpa only [Function.update_self] using hA
  · simpa only [Function.update_of_ne h] using hS i

end MatM

/-- An integral over an interval with a measurable upper end is measurable in the parameter. -/
theorem interval_measurable {f : α → ℝ → ℂ} (hf : Measurable fun p : α × ℝ => f p.1 p.2) {b : α → ℝ}
    (hb : Measurable b) : Measurable fun x => ∫ y in (0 : ℝ)..b x, f x y := by
  have key : ∀ {c d : α → ℝ}, Measurable c → Measurable d →
      Measurable fun x => ∫ y in Ioc (c x) (d x), f x y := by
    intro c d hc hd
    have hs : MeasurableSet {p : α × ℝ | c p.1 < p.2 ∧ p.2 ≤ d p.1} :=
      (measurableSet_lt (hc.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hd.comp measurable_fst))
    have h := ((hf.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have e : (fun x => ∫ y in Ioc (c x) (d x), f x y) = fun x => ∫ y,
        {p : α × ℝ | c p.1 < p.2 ∧ p.2 ≤ d p.1}.indicator (fun p => f p.1 p.2) (x, y) := by
      funext x
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    rw [e]
    exact h
  exact (key measurable_const hb).sub (key hb measurable_const)

/-- The integral of a product over a momentum is measurable in the parameter. -/
theorem integral_mul_measurable {f g : α × E4 → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ∫ l : E4, f (x, l) * g (x, l) :=
  ((hf.mul hg).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ### Numerators and denominators -/

theorem sqE_measurable : Measurable sqE := by
  unfold sqE
  fun_prop

theorem castE_measurable (μ : Fin 4) : Measurable fun k : E4 => castE k μ := by
  unfold castE
  fun_prop

theorem electronDen_measurable (m : ℝ) : Measurable (electronDen m) := by
  have := sqE_measurable
  unfold electronDen
  fun_prop

/-- The numerator of a propagator. -/
theorem numE_measurable (M : ℝ) {v : α → Fin 4 → ℂ} (hv : ∀ μ, Measurable fun x => v x μ) :
    MatM fun x => numE M (v x) :=
  (MatM.const _).sub (MatM.sum _ fun μ _ => (MatM.const _).smul (hv μ))

theorem lineNum_measurable (m : ℝ) : MatM fun k : E4 => numE m (restE m - castE k) :=
  numE_measurable m fun μ => measurable_const.sub (castE_measurable μ)

theorem lineProp_measurable : MatM lineProp :=
  (lineNum_measurable 1).smul (electronDen_measurable 1).inv

/-! ### The open line -/

/-- Four measurable momenta. -/
theorem segment_measurable {k₁ k₃ : α → E4} (h₁ : Measurable k₁) (h₃ : Measurable k₃) (r : Fin 4) :
    Measurable fun x => segment (k₁ x) (k₃ x) r := by
  fin_cases r
  · exact measurable_const
  · exact h₁
  · exact h₃
  · exact measurable_const

theorem bare_measurable {κ : α → Fin 4 → E4} (hκ : ∀ r, Measurable fun x => κ x r) (r : Fin 4) :
    MatM fun x => bare (κ x) r := by
  unfold bare
  by_cases h : r = 0 ∨ r = 3
  · simp only [h, ite_true]
    exact MatM.const 1
  · simp only [h, ite_false]
    exact lineProp_measurable.comp (hκ r)

/-- The segments with the inner photon. -/
theorem dressed_measurable {κ : α → Fin 4 → E4} (hκ : ∀ r, Measurable fun x => κ x r) {l : α → E4}
    (hl : Measurable l) (ν i j r : Fin 4) : MatM fun x => dressed (κ x) (l x) ν i j r := by
  have hb := bare_measurable hκ
  have hp : MatM fun x => lineProp (κ x r + l x) := lineProp_measurable.comp ((hκ r).add hl)
  have h1 : MatM fun x => if r = i then bare (κ x) r * gammaE ν else 1 := by
    by_cases h : r = i
    · simp only [h, ite_true]
      exact (hb i).mul (MatM.const _)
    · simp only [h, ite_false]
      exact MatM.const 1
  have h2 : MatM fun x => if r = j then gammaE ν * bare (κ x) r else 1 := by
    by_cases h : r = j
    · simp only [h, ite_true]
      exact (MatM.const _).mul (hb j)
    · simp only [h, ite_false]
      exact MatM.const 1
  unfold dressed
  by_cases h : r < i ∨ j < r
  · simp only [h, ite_true]
    exact hb r
  · simp only [h, ite_false]
    exact (h1.mul hp).mul h2

theorem lineWord_measurable {S : α → Fin 4 → Mat} (hS : ∀ r, MatM fun x => S x r)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Measurable fun x => lineWord (S x) a u ρ := by
  have c (A : Mat) : MatM fun _ : α => A := MatM.const A
  exact ((((((((hS 0).mul (c _)).mul (hS 1)).mul (c _)).mul (hS 2)).mul (c _)).mul (hS 3)).mul
    (c _)).trace

/-- **The line with one inner photon**, jointly in the photon parameter and the loop photons. -/
theorem chordLine_measurable (c : Fin 4 × Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun x : ℝ × E4 × E4 => chordLine x.1 c x.2.1 x.2.2 a u ρ := by
  have h1 : Measurable fun p : (ℝ × E4 × E4) × E4 => (Real.exp (-(p.1.1 * sqE p.2)) : ℂ) := by
    have := sqE_measurable
    fun_prop
  have h2 : Measurable fun p : (ℝ × E4 × E4) × E4 =>
      ∑ ν, lineWord (dressed (segment p.1.2.1 p.1.2.2) p.2 ν c.1 c.2) a u ρ := by
    have h₁ : Measurable fun p : (ℝ × E4 × E4) × E4 => p.1.2.1 := by fun_prop
    have h₃ : Measurable fun p : (ℝ × E4 × E4) × E4 => p.1.2.2 := by fun_prop
    exact Finset.measurable_fun_sum _ fun ν _ => lineWord_measurable
      (dressed_measurable (segment_measurable h₁ h₃) measurable_snd ν c.1 c.2) a u ρ
  exact (integral_mul_measurable h1 h2).const_mul _

theorem electronLine_measurable (m : ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun k : E4 × E4 => electronLine m k.1 k.2 a u ρ := by
  have c (A : Mat) : MatM fun _ : E4 × E4 => A := MatM.const A
  have h1 : MatM fun k : E4 × E4 => numE m (restE m - castE k.1) :=
    (lineNum_measurable m).comp measurable_fst
  have h3 : MatM fun k : E4 × E4 => numE m (restE m - castE k.2) :=
    (lineNum_measurable m).comp measurable_snd
  exact (((((((c _).mul h1).mul (c _)).mul h3).mul (c _)).mul (c _)).trace).div
    (((electronDen_measurable m).comp measurable_fst).mul
      ((electronDen_measurable m).comp measurable_snd))

theorem massLine_measurable (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun k : E4 × E4 => massLine k.1 k.2 a u ρ := by
  unfold massLine
  have hb := bare_measurable (segment_measurable (measurable_fst (α := E4) (β := E4))
    measurable_snd)
  refine Finset.measurable_fun_sum _ fun q _ => lineWord_measurable (fun r => ?_) a u ρ
  refine (hb r).mul ?_
  by_cases h : r = q
  · simp only [h, ite_true]
    exact hb q
  · simp only [h, ite_false]
    exact MatM.const 1

/-! ### The counterterms and the renormalized line -/

/-- The density of the charge counterterm is measurable. -/
theorem waveOne_measurable : Measurable waveOne := by
  have h : Measurable fun p : ℝ × ℝ => (1 - p.2 / (p.1 + p.2)) *
      (2 * p.2 * (2 + (4 - 2) * (p.2 / (p.1 + p.2))) - (4 - 2)) *
        ThreeLoopE.OneFix.oneW 4 p.1 p.2 := by
    unfold ThreeLoopE.OneFix.oneW
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi 0))).measurable.div_const 4

/-- The density of the mass shift agrees with a measurable function on the positive axis. -/
theorem massOne_eqOn : ∃ g : ℝ → ℝ, Measurable g ∧ EqOn massOne g (Ioi 0) := by
  have h : Measurable fun p : ℝ × ℝ => QuenchedLoop.Electron.massKernel p.1 p.2 := by
    unfold QuenchedLoop.Electron.massKernel
    fun_prop
  exact ⟨_, (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi 0))).measurable.neg.div_const 4,
      fun t ht => QuenchedLoop.Electron.massOne_eq ht⟩

/-- The density of the mass shift is measurable on the positive axis. -/
theorem massOne_measurable : AEStronglyMeasurable massOne (volume.restrict (Ioi 0)) := by
  obtain ⟨g, hg, he⟩ := massOne_eqOn
  exact hg.aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (he ht).symm)

/-- The renormalized line agrees with a measurable function for positive photon parameters. -/
theorem radLine_eqOn (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ∃ g : ℝ × E4 × E4 → ℂ, Measurable g ∧
    EqOn (fun x => radLine x.1 x.2.1 x.2.2 a u ρ) g region := by
  obtain ⟨g, hg, he⟩ := massOne_eqOn
  refine ⟨fun x => ∑ c ∈ chords, chordLine x.1 c x.2.1 x.2.2 a u ρ +
    waveOne x.1 * electronLine 1 x.2.1 x.2.2 a u ρ - g x.1 * massLine x.2.1 x.2.2 a u ρ,
      ?_, fun x hx => ?_⟩
  · exact ((Finset.measurable_fun_sum _ fun c _ => chordLine_measurable c a u ρ).add
      ((Complex.measurable_ofReal.comp (waveOne_measurable.comp measurable_fst)).mul
        ((electronLine_measurable 1 a u ρ).comp measurable_snd))).sub
          ((Complex.measurable_ofReal.comp (hg.comp measurable_fst)).mul
            ((massLine_measurable a u ρ).comp measurable_snd))
  · simp only [radLine, he hx.1]

theorem region_measurableSet : MeasurableSet region := measurableSet_Ioi.prod MeasurableSet.univ

/-- **The renormalized line** is measurable on the domain of integration. -/
theorem radLine_measurable (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    AEStronglyMeasurable (fun x : ℝ × E4 × E4 => radLine x.1 x.2.1 x.2.2 a u ρ)
      (volume.restrict region) := by
  obtain ⟨g, hg, he⟩ := radLine_eqOn a u ρ
  exact hg.aestronglyMeasurable.congr
    ((ae_restrict_mem region_measurableSet).mono fun x hx => (he hx).symm)

/-- The renormalized line at fixed loop photons. -/
theorem radLine_slice_measurable (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    AEStronglyMeasurable (fun s => radLine s k₁ k₃ a u ρ) (volume.restrict (Ioi 0)) := by
  obtain ⟨g, hg, he⟩ := radLine_eqOn a u ρ
  exact (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      (he (show (s, k₁, k₃) ∈ region from ⟨hs, mem_univ _⟩)).symm)

/-! ### The closed loop -/

theorem loopWord_measurable (H : Fin 5 → Mat) {S : α → Fin 5 → Mat}
    (hS : ∀ i, MatM fun x => S x i) : Measurable fun x => loopWord H (S x) := by
  have c (A : Mat) : MatM fun _ : α => A := MatM.const A
  exact (((((((((c _).mul (hS 0)).mul (c _)).mul (hS 1)).mul (c _)).mul (hS 2)).mul (c _)).mul
    (hS 3)).mul (c _) |>.mul (hS 4)).trace

theorem loopNum₂_measurable (H : Fin 5 → Mat) {S : α → Fin 5 → Mat}
    (hS : ∀ i, MatM fun x => S x i) : Measurable fun x => loopNum₂ H (S x) := by
  unfold loopNum₂
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    Finset.measurable_fun_sum _ fun ν _ => loopWord_measurable H
      (MatM.update (MatM.update hS (MatM.const _) i) (MatM.const _) j)

theorem loopNum₄_measurable (H : Fin 5 → Mat) {S : α → Fin 5 → Mat}
    (hS : ∀ i, MatM fun x => S x i) : Measurable fun x => loopNum₄ H (S x) := by
  unfold loopNum₄
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    Finset.measurable_fun_sum _ fun h _ => Finset.measurable_fun_sum _ fun l _ => ?_
  by_cases hl : h ≠ j ∧ l ≠ j
  · simp only [ite_eq_left hl]
    exact Finset.measurable_fun_sum _ fun ν _ => Finset.measurable_fun_sum _ fun τ _ =>
      loopWord_measurable H (MatM.update (MatM.update (MatM.update (MatM.update hS
        (MatM.const _) i) (MatM.const _) j) (MatM.const _) h) (MatM.const _) l)
  · simp only [ite_eq_right hl]
    exact measurable_const

/-- The integrand of the loop, jointly in the photons and the Feynman parameters. -/
theorem loopTerm_measurable (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun x : ((E4 × E4) × ℝ) × ℝ => loopTerm σ j x.1.1.1 x.1.1.2 x.1.2 x.2 a u ρ := by
  have hS (i : Fin 5) : MatM fun x : ((E4 × E4) × ℝ) × ℝ =>
      loopNumerator x.1.1.1 x.1.1.2 x.1.2 x.2 (loopLine σ j i) := by
    refine numE_measurable 1 fun μ => (castE_measurable μ).comp ?_
    have h0 : Measurable fun x : ((E4 × E4) × ℝ) × ℝ =>
        (![0, x.1.1.1, x.1.1.2] : Fin 3 → E4) (loopLine σ j i) := by
      generalize loopLine σ j i = q
      fin_cases q
      · exact measurable_const
      · exact measurable_fst.comp (measurable_fst.comp measurable_fst)
      · exact measurable_snd.comp (measurable_fst.comp measurable_fst)
    fun_prop
  have hw : Measurable fun x : ((E4 × E4) × ℝ) × ℝ => loopWeight σ j x.1.2 x.2 := by
    unfold loopWeight
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fun_prop
  have hD : Measurable fun x : ((E4 × E4) × ℝ) × ℝ => loopDen x.1.1.1 x.1.1.2 x.1.2 x.2 := by
    have := sqE_measurable
    unfold loopDen denA
    fun_prop
  have h0 := loopWord_measurable (loopVertex σ j a u ρ) hS
  have h2 := loopNum₂_measurable (loopVertex σ j a u ρ) hS
  have h4 := loopNum₄_measurable (loopVertex σ j a u ρ) hS
  have hC : Measurable fun x : ((E4 × E4) × ℝ) × ℝ =>
      (loopDen x.1.1.1 x.1.1.2 x.1.2 x.2 : ℂ) := Complex.measurable_ofReal.comp hD
  simp only [loopTerm, loopNum₀]
  exact (Complex.measurable_ofReal.comp hw).mul ((((h0.const_mul 2).div (hC.pow_const 3)).add
    (h2.div ((hC.pow_const 2).const_mul 2))).add (h4.div (hC.const_mul 4)))

theorem loopParam_measurable (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun x : ((E4 × E4) × ℝ) × ℝ => loopParam x.1.1.1 x.1.1.2 x.1.2 x.2 a u ρ := by
  have key (σ : Fin 6) (L : List (Fin 4)) : Measurable fun x : ((E4 × E4) × ℝ) × ℝ =>
      (L.map fun j => loopTerm σ j x.1.1.1 x.1.1.2 x.1.2 x.2 a u ρ).sum := by
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil]; exact measurable_const
    | cons j L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (loopTerm_measurable σ j a u ρ).add ih
  unfold loopParam
  exact Finset.measurable_fun_sum _ fun σ _ => measurable_const.mul (key σ _)

/-- **The closed loop** is measurable, jointly in the two photons. -/
theorem loopTensor_measurable (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun k : E4 × E4 => loopTensor k.1 k.2 a u ρ := by
  unfold loopTensor
  exact interval_measurable (f := fun (k : E4 × E4) x => ∫ y in (0 : ℝ)..(1 - x),
    loopParam k.1 k.2 x y a u ρ) (interval_measurable (loopParam_measurable a u ρ)
      (measurable_const.sub measurable_snd)) measurable_const

/-! ### The integrands -/

/-- The contraction of the line with a loop of mass `M`. -/
theorem contraction_measurable (M : ℝ) :
    AEStronglyMeasurable (fun x : ℝ × E4 × E4 => contraction M x.1 x.2.1 x.2.2)
      (volume.restrict region) := by
  unfold contraction
  refine Finset.aestronglyMeasurable_fun_sum _ fun a _ => Finset.aestronglyMeasurable_fun_sum _
    fun u _ => Finset.aestronglyMeasurable_fun_sum _ fun ρ _ => (radLine_measurable a u ρ).mul ?_
  have h : Measurable fun x : ℝ × E4 × E4 => (M⁻¹ • x.2.1, M⁻¹ • x.2.2) := by fun_prop
  exact ((loopTensor_measurable a u ρ).comp h).aestronglyMeasurable

/-- **The integrand of the coefficient** is measurable on the domain of integration. -/
theorem density_measurable : AEStronglyMeasurable density (volume.restrict region) := by
  have h : Measurable fun x : ℝ × E4 × E4 => (sqE x.2.1 * sqE (x.2.2 - x.2.1) * sqE x.2.2)⁻¹ := by
    have := sqE_measurable
    fun_prop
  exact h.aestronglyMeasurable.mul
    (Complex.continuous_re.comp_aestronglyMeasurable (contraction_measurable 1))

/-- The integrand at fixed regulators is measurable on the domain of integration. -/
theorem densityReg_measurable (μ Λ M : ℝ) :
    AEStronglyMeasurable (densityReg μ Λ M) (volume.restrict region) := by
  have h : Measurable fun x : ℝ × E4 × E4 => photonW μ Λ x.1 * (photonE μ Λ (sqE x.2.1) *
      photonE μ Λ (sqE (x.2.2 - x.2.1)) * photonE μ Λ (sqE x.2.2)) := by
    have := sqE_measurable
    unfold photonW photonE
    fun_prop
  exact h.aestronglyMeasurable.mul
    (Complex.continuous_re.comp_aestronglyMeasurable (contraction_measurable M))

end QED.FourLoop.OpenPhoton

end
