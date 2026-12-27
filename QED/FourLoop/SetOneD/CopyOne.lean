/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyRooted
public import QED.FourLoop.SetOneD.ElectronFanPiece
public import QED.FourLoop.SetOneD.ElectronFanBraid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops with one photon and one mass insertion without their singular part

* `pieceSlope`: the statement `PieceSlope`, the case of two photon parameters and six electron
  parameters of `Fan.piece_slope`.
* `pieceOne`: the piece of a table with one photon parameter and five electron parameters.
* `LinkOne S l`: term 0 of the table `S` is the word `l`; `SubtractOne T`: the terms 1 of the tables
  add up to the singular part. These are
  statements; for the tables `oneTable` they are proved as `Electron.oneTable_link`
  (ElectronMassTables.lean) and `Electron.subtractOne` (InnerOneSum.lean).
* `restOne_rooted`: from tables with these two properties and with the finite conditions
  `Fan.SetsOK`, the function `restOne` and `s` times its derivative are at most `√s` times a
  constant times `logMajor (1 / 34)`, which is integrable.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.FourLoop.Nested
open QED.ThreeLoopE.SetEPC (pMaj)
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Copies

noncomputable section

/-! ### Two photon parameters -/

theorem nine_point (p : (ℝ × ℝ) × (Fin 6 → ℝ)) (y : ℝ) :
    nine p y = Fan.point (N := 8) (Fin.cons p.1.1 (Fin.cons p.1.2 p.2)) y := by
  funext i
  fin_cases i <;> rfl

/-- **The derivative of a piece of a table** with two photon parameters. -/
theorem pieceSlope : PieceSlope := by
  intro S K h0 hK p hp s hs
  have hα : ∀ i, 0 < (Fin.cons p.1.1 (Fin.cons p.1.2 p.2) : Fin 8 → ℝ) i := by
    refine Fin.cases hp.1.1 fun i => ?_
    refine Fin.cases hp.1.2 (fun i => ?_) i
    exact hp.2 i
  have h := Fan.piece_slope hK hα h0 (by norm_num) hs
  have e : Fan.major (N := 8) (1 / 34) (Fin.cons p.1.1 (Fin.cons p.1.2 p.2)) =
      rayMajor 6 (1 / 34) p := by
    rw [Fan.major, Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    rfl
  have e' : (fun s => piece S s p) =
      fun s => Fan.piece (N := 8) S s (Fin.cons p.1.1 (Fin.cons p.1.2 p.2)) := by
    funext s
    simp only [piece, nine_point]
    rfl
  rw [e] at h
  rw [e', congrFun e' s]
  exact h

/-! ### One photon parameter -/

/-- The six parameters of a table with one photon. -/
def six (p : ℝ × (Fin 5 → ℝ)) : Fin 6 → ℝ := Fin.cons p.1 p.2

/-- The piece of a table with the photon parameter `p.1` and the electron parameters `p.2`. -/
def pieceOne (S : Data) (s : ℝ) (p : ℝ × (Fin 5 → ℝ)) : ℝ := Fan.piece S s (six p)

theorem six_point (a : ℝ) (α : Fin 5 → ℝ) (y : ℝ) :
    Fan.point (six (a, α)) y = ![a, α 0, α 1, α 2, α 3, α 4, y] := by
  funext i
  fin_cases i <;> rfl

theorem six_pos {p : ℝ × (Fin 5 → ℝ)} (h1 : 0 < p.1) (h2 : p.2 ∈ posT 5) (i : Fin 6) :
    0 < six p i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h1
  · exact h2 i

theorem six_measurable : Measurable six := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

theorem six_major (δ : ℝ) (p : ℝ × (Fin 5 → ℝ)) :
    Fan.major δ (six p) = logMajor δ p.1 * Fan.major δ p.2 := by
  rw [Fan.major, Fin.prod_univ_succ]
  rfl

section Majorant

variable {S : Data} {K δ : ℝ}

theorem pieceOne_rooted (h0 : 0 ≤ K) (hδ : 0 < δ)
    (hK : ∀ α : Fin 7 → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj δ α) :
    Rooted ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (posT 5)))
      (fun p s => pieceOne S s p) fun p => K * (logMajor δ p.1 * Fan.major δ p.2) where
  meas s hs := ((Fan.piece_measurable S hs).comp six_measurable).aestronglyMeasurable
  major := ((logMajor_integrable hδ).mul_prod (Fan.major_integrable hδ)).const_mul K
  bound := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_posT 5))] with p hp s hs
    rw [← six_major]
    exact Fan.piece_slope hK (six_pos hp.1 hp.2) h0 hδ.le hs

/-- The piece is integrable over the electron parameters. -/
theorem pieceOne_integrable (h0 : 0 ≤ K) (hδ : 0 < δ)
    (hK : ∀ α : Fin 7 → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj δ α) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) : IntegrableOn (fun α => pieceOne S s (a, α)) (posT 5) := by
  refine (((Fan.major_integrable hδ).const_mul (logMajor δ a)).const_mul K).const_mul √s |>.mono'
    (((Fan.piece_measurable S hs).comp six_measurable).comp
      measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_posT 5)] with α hα
  exact six_major δ (a, α) ▸ (Fan.piece_slope hK (six_pos ha hα) h0 hδ.le hs).2.1

end Majorant

/-! ### The link between the tables and the words -/

/-- **Term 0 of the table `S` is the word `l`**, as a statement: 8 times the second derivative of
its density in the squared external momentum `y ^ 2`, at electron mass one. For the tables
`oneTable` it is proved as `Electron.oneTable_link` in ElectronMassTables.lean. -/
def LinkOne (S : Data) (l : List (Letter 1)) : Prop :=
  ∀ a, 0 < a → ∀ α ∈ posT 5, ∀ y : ℝ, 0 < y →
    8 * iteratedDeriv 2 (expCurve (massRate l ![a] α) (massCoeff l ![a] α)) (y ^ 2) =
      ((only S 0).dens 4 ![a, α 0, α 1, α 2, α 3, α 4, y]).re

/-- **The terms 1 of the tables add up to the singular part** of `restOne`, integrated over the
electron parameters, as a statement. For the tables `oneTable` it is proved as
`Electron.subtractOne` in InnerOneSum.lean. -/
def SubtractOne (T : List (Letter 1) → Data) : Prop :=
  ∀ a, 0 < a → ∀ s, 0 < s →
    1 / 12 * ∑ l ∈ loopWords 1 1, ∫ α in posT 5, pieceOne (only (T l) 1) s (a, α) =
      -(singular a * (2 * nonePart 2 s + nonePart 1 s))

/-- The part of second order is integrable if the coefficients are, also with the rate in front. -/
theorem expRest_integrable {A : Type} [MeasurableSpace A] {μ : Measure A} {r : A → ℝ}
    {q : A → Fin 4 → ℝ} (hr : AEStronglyMeasurable r μ) (h0 : ∀ᵐ α ∂μ, 0 ≤ r α)
    (hq : ∀ k, Integrable (fun α => q α k) μ) (hs : Integrable (fun α => r α * q α 0) μ) {z : ℝ}
    (hz : 0 ≤ z) : Integrable (fun α => expRest (r α) (q α) z) μ := by
  have hr' := hr.aemeasurable
  have hq' (k : Fin 4) : AEMeasurable (fun α => q α k) μ := (hq k).aestronglyMeasurable.aemeasurable
  have hb : Integrable (fun α => z * |r α * q α 0| + z * |q α 1| +
      (z ^ 2 * |q α 2| + z ^ 3 * |q α 3|)) μ :=
    ((hs.abs.const_mul z).add ((hq 1).abs.const_mul z)).add
      (((hq 2).abs.const_mul (z ^ 2)).add ((hq 3).abs.const_mul (z ^ 3)))
  refine hb.mono' ?_ ?_
  · have h0 := hq' 0
    have h1 := hq' 1
    have h2 := hq' 2
    have h3 := hq' 3
    unfold expRest
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [h0] with α hα
    have hx : 0 ≤ z * r α := mul_nonneg hz hα
    have e1 : Real.exp (-(z * r α)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e0 : 0 ≤ Real.exp (-(z * r α)) := (Real.exp_pos _).le
    have e2 : 1 - z * r α ≤ Real.exp (-(z * r α)) := by
      have := Real.add_one_le_exp (-(z * r α)); linarith
    have b1 : |Real.exp (-(z * r α)) - 1 + z * r α| ≤ z * r α :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have b2 : |Real.exp (-(z * r α)) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have b3 : |Real.exp (-(z * r α))| ≤ 1 := by rwa [abs_of_nonneg e0]
    rw [expRest, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg hα, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hz b2) (abs_nonneg _)
    · rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) b3).trans ((abs_add_le _ _).trans (le_of_eq ?_))
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hz 2), abs_of_nonneg (pow_nonneg hz 3)]

/-- The rest of a word with one photon and one mass insertion is integrable. -/
theorem word_integrable {l : List (Letter 1)} (hl : l ∈ loopWords 1 1) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) : IntegrableOn
      (fun α => expRest (massRate l ![a] α) (massCoeff l ![a] α) s) (posT 5) := by
  have ht : ∀ i, 0 < (![a] : Fin 1 → ℝ) i := fun i => by fin_cases i; exact ha
  refine expRest_integrable (photonRate_meas l _).aestronglyMeasurable ?_
    (fun k => by simpa [IntegrableOn] using photonCoeff_integrable hl ht (j := 0) (by norm_num) k)
    (by simpa [IntegrableOn] using photonCoeff_integrable hl ht (j := 1) le_rfl 0) hs.le
  filter_upwards [ae_restrict_mem (measurableSet_posT 5)] with α hα
  exact (photonRate_bounds l ht hα).1

/-- A table with two terms. -/
theorem dens_two {S : Data} (h : S.terms.length = 2) {n : ℕ} (d : ℂ) (α : Fin n → ℝ) :
    S.dens d α = (only S 0).dens d α + (only S 1).dens d α := by
  obtain ⟨P, A, nu, terms⟩ := S
  obtain ⟨X, Y, rfl⟩ := List.length_eq_two.1 h
  simp only [Data.dens, only, Data.tm, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add]
  rfl

section Link

variable {S : Data} {l : List (Letter 1)} {a : ℝ} {α : Fin 5 → ℝ}

theorem link_point (h : LinkOne S l) (ha : 0 < a) (hα : α ∈ posT 5) {u : ℝ} (hu : 0 < u) :
    ((only S 0).dens 4 (Fan.point (six (a, α)) √u)).re =
      8 * iteratedDeriv 2 (expCurve (massRate l ![a] α) (massCoeff l ![a] α)) u := by
  rw [six_point, ← h a ha α hα _ (Real.sqrt_pos.2 hu), Real.sq_sqrt hu.le]

/-- The piece of term 0 is the rest of the word. -/
theorem piece_word (h : LinkOne S l) (ha : 0 < a) (hα : α ∈ posT 5) {s : ℝ} (hs : 0 < s) :
    pieceOne (only S 0) s (a, α) =
      expRest (massRate l ![a] α) (massCoeff l ![a] α) s / s := by
  have e : ∫ u in (0 : ℝ)..s,
      (s - u) * ((only S 0).dens 4 (Fan.point (six (a, α)) √u)).re =
        8 * expRest (massRate l ![a] α) (massCoeff l ![a] α) s := by
    rw [expRest_integral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (.of_forall fun u hu => ?_)
    rw [uIoc_of_le hs.le] at hu
    rw [link_point h ha hα hu.1]
    ring
  rw [pieceOne, Fan.piece, e, mul_div_mul_left _ _ (by norm_num)]

theorem piece_two {K δ : ℝ} (h0 : 0 ≤ K) (hδ : 0 < δ)
    (hK : ∀ α : Fin 7 → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj δ α)
    (h2 : S.terms.length = 2) (h : LinkOne S l) (ha : 0 < a) (hα : α ∈ posT 5) {s : ℝ}
    (hs : 0 < s) : pieceOne S s (a, α) =
      pieceOne (only S 0) s (a, α) + pieceOne (only S 1) s (a, α) := by
  have i : IntervalIntegrable (fun u => (S.dens 4 (Fan.point (six (a, α)) √u)).re) volume 0 s :=
    Fan.table_integrable hK (six_pos (p := (a, α)) ha hα) h0 hδ.le 0 s
  have i0 : IntervalIntegrable (fun u => ((only S 0).dens 4 (Fan.point (six (a, α)) √u)).re)
      volume 0 s := by
    have hc : Continuous fun u =>
        8 * iteratedDeriv 2 (expCurve (massRate l ![a] α) (massCoeff l ![a] α)) u :=
      continuous_const.mul ((curve_smooth _ _).continuous_iteratedDeriv 2 (by simp))
    refine (hc.intervalIntegrable 0 s).congr fun u hu => ?_
    rw [uIoc_of_le hs.le] at hu
    exact (link_point h ha hα hu.1).symm
  have i1 : IntervalIntegrable (fun u => ((only S 1).dens 4 (Fan.point (six (a, α)) √u)).re)
      volume 0 s := by
    refine (i.sub i0).congr fun u _ => ?_
    simp only [dens_two h2, Complex.add_re, add_sub_cancel_left]
  have hm : ContinuousOn (fun u : ℝ => s - u) (uIcc 0 s) := by fun_prop
  simp only [pieceOne, Fan.piece]
  rw [← add_div, ← intervalIntegral.integral_add (i0.continuousOn_mul hm)
    (i1.continuousOn_mul hm)]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [dens_two h2, Complex.add_re, mul_add]

end Link

/-! ### The bound -/

/-- **The conditions on the tables of the twelve words** with one photon and one mass insertion. -/
structure OneTables (T : List (Letter 1) → Data) : Prop where
  two : ∀ l ∈ loopWords 1 1, (T l).terms.length = 2
  sets : ∀ l ∈ loopWords 1 1, ∃ R, Fan.SetsOK 6 1 6 1 34 (T l) R
  link : ∀ l ∈ loopWords 1 1, LinkOne (T l) l
  subtract : SubtractOne T

/-- The majorant of a table at `d = 4`. -/
theorem majorOne {S : Data} {R : ℕ → Ray} (h : Fan.SetsOK 6 1 6 1 34 S R) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ α : Fin 7 → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj (1 / 34) α := by
  obtain ⟨K, h0, H⟩ := Fan.majorant (by norm_num) (by norm_num) h
  exact ⟨K, h0, fun α hα => by simpa using H 4 (by simp) α hα⟩

/-- `restOne` as the sum of the integrals of the pieces of the tables. -/
theorem restOne_eq {T : List (Letter 1) → Data} (h : OneTables T) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) : restOne a s =
      1 / 12 * ∑ l ∈ loopWords 1 1, ∫ α in posT 5, pieceOne (T l) s (a, α) := by
  have hw : ∀ l ∈ loopWords 1 1, IntegrableOn
      (fun α => expRest (massRate l ![a] α) (massCoeff l ![a] α) s / s) (posT 5) :=
    fun l hl => (word_integrable hl ha hs).div_const s
  have split : ∀ l ∈ loopWords 1 1, ∫ α in posT 5, pieceOne (T l) s (a, α) =
      (∫ α in posT 5, expRest (massRate l ![a] α) (massCoeff l ![a] α) s / s) +
        ∫ α in posT 5, pieceOne (only (T l) 1) s (a, α) := by
    intro l hl
    obtain ⟨R, hR⟩ := h.sets l hl
    obtain ⟨K, h0, hK⟩ := majorOne hR
    have e : EqOn (fun α => pieceOne (T l) s (a, α)) (fun α =>
        expRest (massRate l ![a] α) (massCoeff l ![a] α) s / s +
          pieceOne (only (T l) 1) s (a, α)) (posT 5) := fun α hα => by
      simp only [piece_two h0 (by norm_num) hK (h.two l hl) (h.link l hl) ha hα hs,
        piece_word (h.link l hl) ha hα hs]
    have i := pieceOne_integrable h0 (by norm_num : (0 : ℝ) < 1 / 34) hK ha hs
    have i1 : IntegrableOn (fun α => pieceOne (only (T l) 1) s (a, α)) (posT 5) :=
      ((i.congr_fun e (measurableSet_posT 5)).sub (hw l hl)).congr (.of_forall fun α => by simp)
    rw [setIntegral_congr_fun (measurableSet_posT 5) e, integral_add (hw l hl) i1]
  have e0 : onePart a s = 1 / 12 * ∑ l ∈ loopWords 1 1, ∫ α in posT 5,
      expRest (massRate l ![a] α) (massCoeff l ![a] α) s / s := by
    rw [← integral_finsetSum _ hw]
    simp only [onePart, ← Finset.sum_div, integral_const_mul, integral_div]
    ring
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, mul_add, h.subtract a ha s hs, ← e0,
    restOne]
  ring

/-- **The bound of the loops with one photon and one mass insertion without their singular part.**
The function and `s` times its derivative are at most `√s` times an integrable function of the
photon parameter. -/
theorem restOne_rooted {T : List (Letter 1) → Data} (h : OneTables T) : ∃ C : ℝ, 0 ≤ C ∧
    Rooted (volume.restrict (Ioi 0)) restOne fun a => C * logMajor (1 / 34) a := by
  have hK : ∀ l, ∃ K : ℝ, 0 ≤ K ∧ (l ∈ loopWords 1 1 →
      ∀ α : Fin 7 → ℝ, (∀ i, 0 < α i) → ‖(T l).dens 4 α‖ ≤ K * pMaj (1 / 34) α) := by
    intro l
    by_cases hl : l ∈ loopWords 1 1
    · obtain ⟨R, hR⟩ := h.sets l hl
      obtain ⟨K, h0, hK⟩ := majorOne hR
      exact ⟨K, h0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hl⟩
  choose K h0 hK using hK
  set J := ∫ α in posT 5, Fan.major (1 / 34) α with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg (measurableSet_posT 5) fun α hα => Fan.major_nonneg hα
  have H := (Rooted.sum (loopWords 1 1) fun l hl =>
    (pieceOne_rooted (h0 l) (by norm_num : (0 : ℝ) < 1 / 34) (hK l hl)).integral).const_mul
      (1 / 12)
  refine ⟨1 / 12 * ∑ l ∈ loopWords 1 1, K l * J, mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun l _ => mul_nonneg (h0 l) hJ0), ?_⟩
  have e : (fun a => 1 / 12 * (∑ l ∈ loopWords 1 1, K l * J) * logMajor (1 / 34) a) =
      fun a => |(1 / 12 : ℝ)| * ∑ l ∈ loopWords 1 1, ∫ α in posT 5,
        K l * (logMajor (1 / 34) a * Fan.major (1 / 34) α) := by
    funext a
    simp only [integral_const_mul, ← hJ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    ring
  rw [e]
  refine H.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha s hs
  exact restOne_eq h ha hs

end

end QED.FourLoop.QuenchedLoop.Copies
