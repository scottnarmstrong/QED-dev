/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.SquareValue
import all QED.FourLoop.Ends.FarRate
import all QED.FourLoop.Ends.Circuits
import all QED.FourLoop.Ends.LineCentre
import all QED.FourLoop.Ends.Laplace

/-!
# The rate at infinity for a label with a squared numerator

* `far_rate_square` bounds each Euler derivative of a limit function by `C * t ^ (-q / den)`
  for `t > 8`. It assumes the family and stripped shell conditions, a passing check and the
  joint limits for every `t > 0`.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone
open QED.DimReg.GaussForm hiding loopVec
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert hiding lineQ wgt labOk

namespace QED.FourLoop.Ends

noncomputable section

open FarLabel

/-- Raising the numerator digit by one permits the line checks for a simple numerator. -/
private theorem square_line_checks {S : Sec} {L κ b : ℕ}
    (hl : squareLines S L κ b = true) :
    farLines S L (κ + 16 ^ b) (some b) = true ∧
      (∀ i < S.N, dgt (κ + 16 ^ b) i = dgt κ i) ∧ dgt κ b = 4 := by
  obtain ⟨hb, hb', hnum, hd, ha, hu, hv⟩ := squareLines_num hl
  have hadd := dgt_add (b := b) (by omega : dgt κ b ≤ 14)
  have hline (i : ℕ) (hi : i < S.N) : dgt (κ + 16 ^ b) i = dgt κ i := by
    simp [hadd, show i ≠ b by omega]
  refine ⟨?_, hline, hnum⟩
  simp only [farLines, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
    Bool.cond_eq_ite, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun i hi => ?_, ⟨⟨⟨⟨hb, hb'⟩, fun i hi => ?_⟩, ha⟩, hu⟩, hv⟩
  · obtain ⟨h6, hsq⟩ := squareLines_line hl ⟨i, hi⟩
    exact ⟨hline i hi ▸ h6, Or.inr (hsq.trans (pow_two _))⟩
  · by_cases he : S.N + i = b
    · simp [hadd, he, hnum]
    · simpa [hadd, he] using hd i hi he

/-- The stripped certificate depends only on the digits of the lines. -/
private theorem far_ok_of_line_digits {S : Sec} {L R κ κ' den : ℕ} {cs : CircuitList}
    (hd : ∀ i < S.N, dgt κ' i = dgt κ i) (hc : farOk S L R κ den cs = true) :
    farOk S L R κ' den cs = true := by
  have hfilter : ((List.range S.N).filter fun i => Nat.blt 6 (dgt κ' i)) =
      (List.range S.N).filter fun i => Nat.blt 6 (dgt κ i) :=
    List.filter_congr (fun i hi => by rw [hd i (List.mem_range.mp hi)])
  have hlines : lines (noExt L S) L κ' den = lines (noExt L S) L κ den := by
    unfold lines
    change List.map _ ((List.range S.N).filter _) =
      List.map _ ((List.range S.N).filter _)
    rw [hfilter]
    exact List.map_congr_left fun i hi => by rw [hd i (List.mem_range.mp (List.mem_filter.mp hi).1)]
  simpa only [farOk, hlines] using hc

/-- Lines that pass the check at infinity with the numerator's digit raised by one give the powers
of a label with a squared numerator. -/
private theorem integral_square_label {P : Prob} {k κ b : ℕ}
    (hl : farLines (P.sec k) P.L (κ + 16 ^ b) (some b) = true) (hn : dgt κ b = 4) :
    ∃ B : Fin ((P.sec k).N + (P.sec k).M), (B : ℕ) = b ∧ ((P.sec k).var B).a = 0 ∧
      IsSquareLab P k (lineEmb (P.sec k) (κ + 16 ^ b)) (p P k (κ + 16 ^ b)) B (idx _ κ) := by
  classical
  obtain ⟨B, hmap, hB, hd⟩ := checked_num_far hl
  cases B with
  | none => simp at hmap
  | some B =>
    have hBval : (B : ℕ) = b := Option.some.inj hmap
    have h := integral_label_far hl (fun i hi => (hB i hi).1) hd
    have hidx (i : Fin ((P.sec k).N + (P.sec k).M)) (hi : i ≠ B) :
        idx _ κ i = idx _ (κ + 16 ^ b) i := by
      have hne : (i : ℕ) ≠ b := fun he => hi (Fin.ext (he.trans hBval.symm))
      simp [idx, dgt_add (b := b) (by omega : dgt κ b ≤ 14), hne]
    refine ⟨B, hBval, (hB B rfl).2.1, h.one_le, ?_, ?_, (h.num B rfl).2, ?_⟩
    · intro i
      rw [hidx _ ((h.num B rfl).2 _)]
      exact h.line i
    · simp [idx, hBval, hn]
    · intro i hi hne
      rw [hidx i hne.symm]
      exact h.off i hi (by simpa [eq_comm] using hne)

/-- A full unit of circuit weight bounds the squares associated with one form. -/
private theorem form_square_bounds {P : Prob} {k κ den : ℕ} {cs : CircuitList}
    (w : Fin (P.L + 1) → ℝ) (hden : 0 < den) (hwt : wtL cs = den)
    (hc : ∀ e ∈ masks cs, IsCirc (u P k κ) (lineEmb (P.sec k) κ) w 0 e.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ orth (Fin (Dim P k κ)), (loopBlock (Q P k κ x)).PosDef →
      loopPair (Q P k κ x) w w ≤ C * cir P k κ den cs x ∧
      centerVal (Q P k κ x) w ^ 2 ≤ C * cir P k κ den cs x * sch P k κ x := by
  let f := lineEmb (P.sec k) κ
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have he : (wt (masks cs) : ℝ) / den = 1 := by rw [wt_masks, hwt, div_self hd]
  obtain ⟨A, hA, ha⟩ := weighted_circuit_bound f den (masks cs)
    (fun x => (loopBlock (Q P k κ x)).PosDef) (fun x => loopPair (Q P k κ x) w w)
    (fun _ => 1) (fun _ _ hp => loopPair_self_nonneg hp w) (fun _ _ _ => zero_le_one)
    (fun e hm => loop_circuit (hc e hm))
  obtain ⟨B, hB, hb⟩ := weighted_circuit_bound f den (masks cs)
    (fun x => (loopBlock (Q P k κ x)).PosDef) (fun x => centerVal (Q P k κ x) w ^ 2)
    (sch P k κ) (fun _ _ _ => sq_nonneg _) (fun _ hx hp => line_schur_nonneg hx hp)
    (fun e hm => by simpa only [sub_zero] using center_circuit (hc e hm))
  refine ⟨max A B, hA.trans (le_max_left _ _), fun x hx hp => ⟨?_, ?_⟩⟩
  · have ha' := ha x (mem_orth.mp hx) hp
    rw [he, Real.rpow_one, Real.one_rpow, one_mul] at ha'
    exact ha'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cir_nonneg cs hx))
  · have hb' := hb x (mem_orth.mp hx) hp
    rw [he, Real.rpow_one, Real.rpow_one] at hb'
    rw [mul_assoc, mul_comm (cir P k κ den cs x)]
    exact hb'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (line_schur_nonneg (mem_orth.mp hx) hp) (cir_nonneg cs hx)))

/-- The coefficients of the squared factor in the external square. -/
private def squareCoeffs {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (v w : Fin (L + 1) → ℝ) (d : ℝ) : ℝ × ℝ × ℝ :=
  let pair := loopPair Q v w
  let selfV := loopPair Q v v
  let selfW := loopPair Q w w
  let cv := centerVal Q v
  let cw := centerVal Q w
  ((((d / 2) ^ 2 + d / 4) * pair ^ 2 + d / 4 * (selfV * selfW)),
    d * (pair * (cv * cw)) + (selfV * cw ^ 2 + selfW * cv ^ 2 + 2 * (pair * (cv * cw))) / 2,
    (cv * cw) ^ 2)

/-- The coefficients after replacing the external square by the parameter minus one. -/
private def endCoeffs (coeff : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (coeff.1 - coeff.2.1 + coeff.2.2, coeff.2.1 - 2 * coeff.2.2, coeff.2.2)

/-- The density in any dimension has the three coefficients of the squared factor. -/
private theorem square_density_formula {P : Prob} {k κ : ℕ}
    (hs₀ : P.s₀ = 0) (hs₁ : P.s₁ = -1)
    (hl : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).isLine P.L = true)
    (hm : ∀ i : Fin (Dim P k κ),
      ((P.sec k).var (lineEmb (P.sec k) κ i)).b = 0 ∧
      ((P.sec k).var (lineEmb (P.sec k) κ i)).a =
        ((P.sec k).var (lineEmb (P.sec k) κ i)).u.getD P.L 0 ^ 2)
    (B : Fin ((P.sec k).N + (P.sec k).M))
    (ha : ((P.sec k).var B).a = 0) (hb : ((P.sec k).var B).b = 0)
    (d t : ℝ) (x : X P k κ) :
    let a := endCoeffs (squareCoeffs (Q P k κ x) (toVec P.L ((P.sec k).var B).u)
      (toVec P.L ((P.sec k).var B).v) d)
    squareDens P k (lineEmb (P.sec k) κ) (p P k κ) B d (1 - t) x =
      fullW P k κ d x * (a.1 + t * a.2.1 + t ^ 2 * a.2.2) *
        Real.exp (-(M P k κ x - sch P k κ x) - t * sch P k κ x) := by
  have hsq : P.sq (1 - t) = t - 1 := by rw [Prob.sq, hs₀, hs₁]; ring
  have hQ := label_form (lineEmb (P.sec k) κ) (1 - t) x (fun i => hl (lineEmb (P.sec k) κ i))
  dsimp only
  rw [squareDens_gauss P k _ _ B d t x hs₀ hs₁ (fun i => hl _) hm, squareFac, insFac, insCross,
    hQ, hsq, Sec.form_m, ha, hb]
  simp only [fullW, squareCoeffs, endCoeffs, Int.cast_zero, zero_mul, zero_add, add_zero, neg_div]
  have hsym : (FarLabel.Q P k κ x).IsSymm := isSymm_sum_vecMulVec (u P k κ) x
  rw [loopPair_comm hsym
    (toVec P.L ((P.sec k).var B).v) (toVec P.L ((P.sec k).var B).u)]
  ring

/-- Bounds for the pairings and centre values control the coefficients in the external square. -/
private theorem square_coeffs_bounds {L : ℕ} {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    {v w : Fin (L + 1) → ℝ} {V W R d : ℝ} (hd : |d - 4| ≤ 1)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hvv : 0 ≤ loopPair Q v v) (hww : 0 ≤ loopPair Q w w)
    (hv : loopPair Q v v ≤ V ^ 2) (hw : loopPair Q w w ≤ W ^ 2)
    (hp : |loopPair Q v w| ≤ V * W)
    (hcv : centerVal Q v ^ 2 ≤ V ^ 2 * R) (hcw : centerVal Q w ^ 2 ≤ W ^ 2 * R) :
    let a := squareCoeffs Q v w d
    |a.1| ≤ 12 * (V * W) ^ 2 ∧
      |a.2.1| ≤ 8 * (V * W) ^ 2 * R ∧ |a.2.2| ≤ (V * W) ^ 2 * R ^ 2 := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  have hd₀ : 0 ≤ d := by linarith
  have hd₅ : d ≤ 5 := by linarith
  have hVW := mul_nonneg hV hW
  have hpair : loopPair Q v w ^ 2 ≤ (V * W) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hself : loopPair Q v v * loopPair Q w w ≤ (V * W) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul hv hw hww (sq_nonneg _)
  have hquad : (centerVal Q v * centerVal Q w) ^ 2 ≤ (V * W) ^ 2 * R ^ 2 := by
    rw [mul_pow, mul_pow V]
    exact (mul_le_mul hcv hcw (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hcenter : |centerVal Q v * centerVal Q w| ≤ V * W * R := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hVW hR)
    exact hquad.trans_eq (mul_pow _ _ _).symm
  have hmix : |loopPair Q v w * (centerVal Q v * centerVal Q w)| ≤ (V * W) ^ 2 * R := by
    rw [abs_mul]
    exact (mul_le_mul hp hcenter (abs_nonneg _) hVW).trans_eq (by ring)
  have hleft : loopPair Q v v * centerVal Q w ^ 2 ≤ (V * W) ^ 2 * R :=
    (mul_le_mul hv hcw (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hright : loopPair Q w w * centerVal Q v ^ 2 ≤ (V * W) ^ 2 * R :=
    (mul_le_mul hw hcv (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  dsimp only [squareCoeffs]
  refine ⟨?_, ?_, (abs_of_nonneg (sq_nonneg _)).trans_le hquad⟩
  · rw [abs_of_nonneg (by positivity)]
    have hdsq : (d / 2) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc
      _ ≤ ((d / 2) ^ 2 + d / 4) * (V * W) ^ 2 + d / 4 * (V * W) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hpair (by positivity))
          (mul_le_mul_of_nonneg_left hself (by positivity))
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hd₀, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hmix' : |2 * (loopPair Q v w * (centerVal Q v * centerVal Q w))| ≤
        2 * ((V * W) ^ 2 * R) := by
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hmix two_pos.le
    have hc := (abs_add_le (loopPair Q v v * centerVal Q w ^ 2 +
      loopPair Q w w * centerVal Q v ^ 2)
      (2 * (loopPair Q v w * (centerVal Q v * centerVal Q w)))).trans
      (add_le_add ((abs_of_nonneg (by positivity)).trans_le (add_le_add hleft hright))
        hmix')
    have hm := mul_le_mul hd₅ hmix (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)
    nlinarith only [hm, hc, mul_nonneg (sq_nonneg (V * W)) hR]

/-- For parameters at least one, shifting the polynomial preserves a bound in powers of the
parameter times the Schur complement. -/
private theorem shifted_coeffs_bounds {a : ℝ × ℝ × ℝ} {J R t : ℝ}
    (hJ : 0 ≤ J) (hR : 0 ≤ R) (ht : 1 ≤ t)
    (ha : |a.1| ≤ 12 * J) (hb : |a.2.1| ≤ 8 * J * R) (hc : |a.2.2| ≤ J * R ^ 2) :
    let c := endCoeffs a
    |c.1| + t * |c.2.1| + t ^ 2 * |c.2.2| ≤ J * (12 + 16 * (t * R) + 4 * (t * R) ^ 2) := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hab : |a.1 - a.2.1| ≤ |a.1| + |a.2.1| := by
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le a.1 (-a.2.1)
  have hbc : |a.2.1 - 2 * a.2.2| ≤ |a.2.1| + |2 * a.2.2| := by
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le a.2.1 (-(2 * a.2.2))
  have h₁ := (abs_add_le (a.1 - a.2.1) a.2.2).trans
    (add_le_add (hab.trans (add_le_add ha hb)) hc)
  have hc' : |2 * a.2.2| ≤ 2 * (J * R ^ 2) := by
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hc two_pos.le
  have h₂ := hbc.trans (add_le_add hb hc')
  dsimp only [endCoeffs]
  refine (add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ht₀))
    (mul_le_mul_of_nonneg_left hc (sq_nonneg _))).trans ?_
  have hlin : 1 + t ≤ 2 * t := by linarith
  have hsq : (1 + t) ^ 2 ≤ (2 * t) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  nlinarith only [mul_le_mul_of_nonneg_right hlin (show 0 ≤ 8 * J * R by positivity),
    mul_le_mul_of_nonneg_right hsq (show 0 ≤ J * R ^ 2 by positivity)]

/-- A quadratic Laplace kernel has the power rate of its half-decay envelope. -/
private theorem quadratic_laplace_rate {α : Type} [MeasurableSpace α] (μ : Measure α)
    (A B C S R g : α → ℝ) (c : ℝ)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hS : Measurable S) (hR : Measurable R) (hpos : ∀ᵐ x ∂μ, 0 ≤ R x)
    (hg : Integrable g μ)
    (hdom : ∀ t : ℝ, 8 < t → ∀ᵐ x ∂μ,
      (|A x| + t * |B x| + t ^ 2 * |C x|) * Real.exp (-S x - t * R x / 2) ≤ t ^ c * g x) :
    ∀ n : ℕ, ∃ K, ∀ t : ℝ, 8 < t →
      |theta^[n] (fun r => ∫ x,
        (A x + r * B x + r ^ 2 * C x) * Real.exp (-S x - r * R x) ∂μ) t| ≤ K * t ^ c := by
  have hp (t : ℝ) (ht : t ∈ Set.Ioi (8 : ℝ)) : 0 < t :=
    lt_trans (by norm_num) ht
  have hAB (t : ℝ) (ht : t ∈ Set.Ioi (8 : ℝ)) :
      ∀ᵐ x ∂μ, envelope A B S R t x ≤ t ^ c * g x := by
    filter_upwards [hdom t ht] with x hx
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le) hx
  have hCQ (t : ℝ) (ht : t ∈ Set.Ioi (8 : ℝ)) :
      ∀ᵐ x ∂μ, envelope 0 C S R t x ≤ t ^ (c - 1) * g x := by
    filter_upwards [hdom t ht] with x hx
    have ht₀ := (hp t ht).le
    apply (mul_le_mul_iff_right₀ (hp t ht)).mp
    calc
      t * envelope 0 C S R t x = t ^ 2 * |C x| * Real.exp (-S x - t * R x / 2) := by
        simp only [envelope, Pi.zero_apply, abs_zero, zero_add]
        ring
      _ ≤ (|A x| + t * |B x| + t ^ 2 * |C x|) * Real.exp (-S x - t * R x / 2) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le
      _ ≤ _ := hx
      _ = t * (t ^ (c - 1) * g x) := by
        rw [← mul_assoc, mul_comm t, ← Real.rpow_add_one (hp t ht).ne', sub_add_cancel]
  have hfirst : EulerBound (Set.Ioi 8) c (lap μ A B S R) :=
    lap_bound _ _ μ A B S R g _ c hA hB hS hR isOpen_Ioi (fun _ ht => hp _ ht) hpos hg hAB
  have hlast : EulerBound (Set.Ioi 8) (c - 1) (lap μ 0 C S R) :=
    lap_bound _ _ μ 0 C S R g _ (c - 1) measurable_const hC hS hR isOpen_Ioi
      (fun _ ht => hp _ ht) hpos hg hCQ
  have hlast' : EulerBound (Set.Ioi 8) c (fun t => t * lap μ 0 C S R t) := by
    have h8 : ∀ t ∈ Set.Ioi (8 : ℝ), 0 < t := hp
    simpa only [sub_add_cancel] using hlast.mul_id isOpen_Ioi h8
  have hEq : Set.EqOn (fun r => ∫ x, (A x + r * B x + r ^ 2 * C x) *
        Real.exp (-S x - r * R x) ∂μ)
      (fun r => lap μ A B S R r + r * lap μ 0 C S R r) (Set.Ioi 8) := by
    intro t ht
    have ht₀ := (hp t ht).le
    have hi {U V : α → ℝ} {a : ℝ} (hU : Measurable U) (hV : Measurable V)
        (he : ∀ᵐ x ∂μ, envelope U V S R t x ≤ t ^ a * g x) :
        Integrable (fun x => (U x + t * V x) * Real.exp (-S x - t * R x)) μ := by
      have hm : Measurable (fun x => (U x + t * V x) * Real.exp (-S x - t * R x)) := by
        fun_prop
      refine (envelope_integrable hU hV hS hR (hp t ht).le
        (hg.const_mul (t ^ a)) he).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hpos] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      unfold envelope
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
      · simpa only [abs_mul, abs_of_pos (hp t ht)] using abs_add_le (U x) (t * V x)
      · nlinarith only [mul_nonneg (hp t ht).le hx]
    have hiAB := hi hA hB (hAB t ht)
    have hiC := hi (U := (0 : α → ℝ)) measurable_const hC (hCQ t ht)
    simp only [lap, ← integral_const_mul]
    rw [← integral_add hiAB (hiC.const_mul t)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [Pi.zero_apply, zero_add]; ring
  intro n
  obtain ⟨K, hK⟩ := (hfirst.add isOpen_Ioi hlast').2 n
  exact ⟨K, fun t ht => by rw [theta_eq hEq n ht]; exact hK t ht⟩


/-- The density coefficients include the factorial and determinant weights. -/
private def weightedCoeffs (P : Prob) (k κ b : ℕ) (d : ℝ) (x : X P k κ) : ℝ × ℝ × ℝ :=
  let a := endCoeffs (squareCoeffs (Q P k κ x) (toVec P.L ((P.sec k).var b).u)
    (toVec P.L ((P.sec k).var b).v) d)
  (fullW P k κ d x * a.1, fullW P k κ d x * a.2.1, fullW P k κ d x * a.2.2)

/-- All three weighted coefficients are measurable at dimension four. -/
private theorem measurable_weightedCoeffs (P : Prob) (k κ b : ℕ) :
    Measurable (fun x => (weightedCoeffs P k κ b 4 x).1) ∧
    Measurable (fun x => (weightedCoeffs P k κ b 4 x).2.1) ∧
    Measurable (fun x => (weightedCoeffs P k κ b 4 x).2.2) := by
  have hW : Measurable (fullW P k κ 4) := by
    simpa only [coeffA, mul_one] using (measurable_coeffs_far P k κ none).1
  have hQ := continuous_Q P k κ
  have hpair (v w : Fin (P.L + 1) → ℝ) : Measurable (fun x => loopPair (Q P k κ x) v w) :=
    measurable_loopPairing hQ (fun _ => measurable_const) (fun _ => measurable_const)
  have hcenter (v : Fin (P.L + 1) → ℝ) : Measurable (fun x => centerVal (Q P k κ x) v) :=
    measurable_const.sub (measurable_loopPairing hQ (fun _ => measurable_const)
      (fun i => (hQ.matrix_elem i.castSucc (Fin.last P.L)).measurable))
  dsimp only [weightedCoeffs, endCoeffs, squareCoeffs]
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

/-- An eighth of the exponential decay bounds the quadratic polynomial uniformly. -/
private theorem square_polynomial_exp {y : ℝ} (hy : 0 ≤ y) :
    (12 + 16 * y + 4 * y ^ 2) * Real.exp (-(y / 8)) ≤ 652 := by
  have he := Real.exp_le_one_iff.mpr (show -(y / 8) ≤ 0 by linarith)
  have h₁ := FarLabel.pow_exp_bound 1 (y := y / 4) (by positivity)
  have h₂ := FarLabel.pow_exp_bound 2 (y := y / 4) (by positivity)
  rw [show y / 4 / 2 = y / 8 by ring] at h₁ h₂
  norm_num [div_pow] at h₁ h₂
  linarith only [he, h₁, h₂]

/-- The coefficient envelope with half decay is bounded by a circuit times a quarter decay. -/
private theorem weighted_square_half {P : Prob} {k κ b : ℕ} {d t H : ℝ} {x : X P k κ}
    (hx : x ∈ orth (Fin (Dim P k κ))) (ht : 8 < t)
    (hdet : 0 ≤ (loopBlock (Q P k κ x)).det) (hR : 0 ≤ sch P k κ x) (hH : 0 ≤ H)
    (ha : let a := endCoeffs (squareCoeffs (Q P k κ x) (toVec P.L ((P.sec k).var b).u)
            (toVec P.L ((P.sec k).var b).v) d)
          |a.1| + t * |a.2.1| + t ^ 2 * |a.2.2| ≤
            H * (12 + 16 * (t * sch P k κ x) + 4 * (t * sch P k κ x) ^ 2)) :
    let a := weightedCoeffs P k κ b d x
    (|a.1| + t * |a.2.1| + t ^ 2 * |a.2.2|) *
        Real.exp (-(M P k κ x - sch P k κ x) - t * sch P k κ x / 2) ≤
      652 * (rawW P k κ d x * Real.exp (-M P k κ x) *
        (H * Real.exp (-(t * sch P k κ x / 4)))) := by
  let R := sch P k κ x
  let M₀ := M P k κ x
  let poly := 12 + 16 * (t * R) + 4 * (t * R) ^ 2
  have ht₀ : 0 ≤ t := by linarith
  have hp : 0 ≤ poly := by dsimp [poly, R]; positivity
  have hweight := factorial_weight (p P k κ) x (mem_orth.mp hx)
  have hD := Real.rpow_nonneg hdet (-(d / 2))
  have hW₀ : 0 ≤ fullW P k κ d x := mul_nonneg hweight.1 hD
  have hW : fullW P k κ d x ≤ rawW P k κ d x :=
    mul_le_mul_of_nonneg_right hweight.2 hD
  have hE : Real.exp (-(M₀ - R) - t * R / 2) ≤
      Real.exp (-M₀) * Real.exp (-(t * R / 4)) * Real.exp (-(t * R / 8)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) hR])
  have hpoly := square_polynomial_exp (mul_nonneg ht₀ hR)
  dsimp only [weightedCoeffs]
  simp only [abs_mul, abs_of_nonneg hW₀]
  calc
    _ ≤ fullW P k κ d x * (H * poly) *
        (Real.exp (-M₀) * Real.exp (-(t * R / 4)) * Real.exp (-(t * R / 8))) := by
      apply mul_le_mul ?_ hE (Real.exp_pos _).le (by positivity)
      convert mul_le_mul_of_nonneg_left ha hW₀ using 1
      ring
    _ = (fullW P k κ d x * (Real.exp (-M₀) * (H * Real.exp (-(t * R / 4))))) *
        (poly * Real.exp (-(t * R / 8))) := by ring
    _ ≤ (rawW P k κ d x * (Real.exp (-M₀) * (H * Real.exp (-(t * R / 4))))) * 652 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hW (by positivity)) hpoly (by positivity)
        (mul_nonneg (hW₀.trans hW) (by positivity))
    _ = _ := by ring

/-- The two form certificates and the external circuit give an integrable coefficient envelope. -/
private theorem square_circuit_envelope {P : Prob} {k κ den q R b : ℕ} {D : ℤ}
    {cr cv cw : CircuitList}
    (hs : (stripped P).Shell k 0 D)
    (hb : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0)
    (hl : farLines (P.sec k) P.L κ (some b) = true)
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hc : farOk (P.sec k) P.L R κ den (cr ++ cv ++ cw) = true)
    (hcr : farCirc (P.sec k) P.L [] 1 cr = true) (hwt : wtL cr = q)
    (hv : wtL cv = den) (hw : wtL cw = den)
    (hcv : farCirc (P.sec k) P.L ((P.sec k).var b).u 0 cv = true)
    (hcw : farCirc (P.sec k) P.L ((P.sec k).var b).v 0 cw = true)
    (hgeo : ∀ x ∈ orth (Fin (Dim P k κ)),
      (loopBlock (Q P k κ x)).PosDef ∧ 0 ≤ sch P k κ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g : X P k κ → ℝ, IntegrableOn g (orth (Fin (Dim P k κ))) ∧
      ∀ d, |d - 4| ≤ δ → ∀ t > (8 : ℝ), ∀ x ∈ orth (Fin (Dim P k κ)),
        let a := weightedCoeffs P k κ b d x
        (|a.1| + t * |a.2.1| + t ^ 2 * |a.2.2|) *
            Real.exp (-(M P k κ x - sch P k κ x) - t * sch P k κ x / 2) ≤
          t ^ (-((q : ℝ) / den)) * g x := by
  have hcv' := circuits_of_sublist hc (fun _ hi => List.mem_append_left _
    (List.mem_append_right _ hi)) hcv
  have hcw' := circuits_of_sublist hc (fun _ hi => List.mem_append_right _ hi) hcw
  let v := toVec P.L ((P.sec k).var b).u
  let w := toVec P.L ((P.sec k).var b).v
  obtain ⟨Kv, hKv, hvb⟩ := form_square_bounds v (far_den hc) hv (by simpa using hcv')
  obtain ⟨Kw, hKw, hwb⟩ := form_square_bounds w (far_den hc) hw (by simpa using hcw')
  have hRate : Rate P k κ q den (fun _ x => cir P k κ den (cv ++ cw) x) := by
    have h := rate_term (q := q) (exts := cr) (cs := cv ++ cw) (s := 0) (v := 0)
      hs hb hl hr (by rwa [← List.append_assoc]) hcr (by simp [hwt]) le_rfl le_rfl hgeo
      (fun _ hx => ⟨cir_nonneg _ hx, le_rfl⟩)
    exact (by simpa only [Real.rpow_zero, one_mul] using h)
  obtain ⟨δ, hδ, g, hg, hRate⟩ := hRate.scale (mul_nonneg hKv hKw)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x => 652 * g x, hg.const_mul 652, ?_⟩
  intro d hd t ht x hx
  obtain ⟨hp, hR⟩ := hgeo x hx
  let V := √(Kv * cir P k κ den cv x)
  let W := √(Kw * cir P k κ den cw x)
  have hV : V ^ 2 = Kv * cir P k κ den cv x :=
    Real.sq_sqrt (mul_nonneg hKv (cir_nonneg cv hx))
  have hW : W ^ 2 = Kw * cir P k κ den cw x :=
    Real.sq_sqrt (mul_nonneg hKw (cir_nonneg cw hx))
  obtain ⟨hv₁, hv₂⟩ := hvb x hx hp
  obtain ⟨hw₁, hw₂⟩ := hwb x hx hp
  rw [← hV] at hv₁ hv₂
  rw [← hW] at hw₁ hw₂
  have hv₀ : 0 ≤ V := Real.sqrt_nonneg _
  have hw₀ : 0 ≤ W := Real.sqrt_nonneg _
  have hpair := (abs_loopPair_le (isSymm_sum_vecMulVec (u P k κ) x) hp v w).trans
    (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hv₀, hv₁⟩) (Real.sqrt_le_iff.mpr ⟨hw₀, hw₁⟩)
      (Real.sqrt_nonneg _) hv₀)
  obtain ⟨ha, hbl, hcl⟩ := square_coeffs_bounds (hd.trans (min_le_right _ _)) hv₀ hw₀ hR
    (loopPair_self_nonneg hp v) (loopPair_self_nonneg hp w) hv₁ hw₁ hpair hv₂ hw₂
  have he := shifted_coeffs_bounds (sq_nonneg (V * W)) hR (show 1 ≤ t by linarith) ha hbl hcl
  have hH : (V * W) ^ 2 = (Kv * Kw) * cir P k κ den (cv ++ cw) x := by
    rw [mul_pow, hV, hW, cir_append]
    ring
  have h := weighted_square_half (b := b) hx ht hp.det_pos.le hR (sq_nonneg (V * W)) he
  rw [hH] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (hRate d (hd.trans (min_le_left _ _)) t ht x hx) (by norm_num)).trans_eq (by ring))


/-- The full density is bounded by its coefficient envelope with half decay. -/
private theorem abs_quadratic_kernel_le {a b c S R t : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) :
    |(a + t * b + t ^ 2 * c) * Real.exp (-S - t * R)| ≤
      (|a| + t * |b| + t ^ 2 * |c|) * Real.exp (-S - t * R / 2) := by
  have hp := (abs_add_le (a + t * b) (t ^ 2 * c)).trans
    (add_le_add (abs_add_le a (t * b)) le_rfl)
  simp only [abs_mul t, abs_mul (t ^ (2 : ℕ)), abs_of_nonneg ht,
    abs_of_nonneg (sq_nonneg t)] at hp
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul hp (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  nlinarith only [mul_nonneg ht hR]

/-- The common envelope identifies the limit and gives its Euler derivative bounds. -/
private theorem far_square_of_envelope {P : Prob} {k K κ κ' q den : ℕ}
    (hs₀ : P.s₀ = 0) (hs₁ : P.s₁ = -1)
    (hline : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).isLine P.L = true)
    (hb : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0)
    (hfine : ∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k)
    (hK : (P.sec k).N + (P.sec k).M = K) (hk : κ / 16 ^ K = k)
    {B : Fin ((P.sec k).N + (P.sec k).M)} (ha : ((P.sec k).var B).a = 0)
    (hl : farLines (P.sec k) P.L κ' (some B) = true)
    (hlabel : IsSquareLab P k (lineEmb (P.sec k) κ') (p P k κ') B (idx _ κ))
    (hbase : ∃ j, IsBase (loopPart (u P k κ')) j)
    (hR : ∀ x ∈ orth (Fin (Dim P k κ')), 0 ≤ sch P k κ' x)
    {δ : ℝ} (hδ : 0 < δ) {g : X P k κ' → ℝ}
    (hg : IntegrableOn g (orth (Fin (Dim P k κ'))))
    (henv : ∀ d, |d - 4| ≤ δ → ∀ t > (8 : ℝ), ∀ x ∈ orth (Fin (Dim P k κ')),
      let a := weightedCoeffs P k κ' B d x
      (|a.1| + t * |a.2.1| + t ^ 2 * |a.2.2|) *
          Real.exp (-(M P k κ' x - sch P k κ' x) - t * sch P k κ' x / 2) ≤
        t ^ (-((q : ℝ) / den)) * g x) :
    Far P K κ q den := by
  let μ := volume.restrict (orth (Fin (Dim P k κ')))
  let a := weightedCoeffs P k κ' B
  let S := fun x => M P k κ' x - sch P k κ' x
  let R := sch P k κ'
  let c : ℝ := -((q : ℝ) / den)
  let dens := squareDens P k (lineEmb (P.sec k) κ') (p P k κ') B
  have hform (d t : ℝ) (x : X P k κ') :
      dens d (1 - t) x = ((a d x).1 + t * (a d x).2.1 + t ^ 2 * (a d x).2.2) *
        Real.exp (-S x - t * R x) := by
    rw [show dens = squareDens P k (lineEmb (P.sec k) κ') (p P k κ') B from rfl,
      square_density_formula hs₀ hs₁ hline
        (fun i => ⟨hb ((P.sec k).lines _), (checked_line_far hl (lineEmb (P.sec k) κ' i)).2⟩)
        B ha (hb B)]
    dsimp only [a, S, R, weightedCoeffs]
    ring
  have hMeas := measurable_weightedCoeffs P k κ' B
  have hLap := quadratic_laplace_rate μ (fun x => (a 4 x).1) (fun x => (a 4 x).2.1)
    (fun x => (a 4 x).2.2) S R g c hMeas.1 hMeas.2.1 hMeas.2.2
    ((measurable_M P k κ').sub (measurable_sch P k κ')) (measurable_sch P k κ')
    ((ae_restrict_mem measurableSet_orth).mono fun x hx => hR x hx) hg
    (fun t ht => (ae_restrict_mem measurableSet_orth).mono fun x hx =>
      henv 4 (by simpa using hδ.le) t ht x hx)
  let Fint := fun t => ∫ x, ((a 4 x).1 + t * (a 4 x).2.1 + t ^ 2 * (a 4 x).2.2) *
    Real.exp (-S x - t * R x) ∂μ
  intro F hF
  have hEq : Set.EqOn F Fint (Set.Ioi 8) := by
    intro t ht
    change 8 < t at ht
    have ht₀ : 0 < t := by linarith
    have hz : 1 - t ∈ Set.Iic (1 : ℝ) := by simp; linarith
    have : (𝓝[Set.Iic (1 : ℝ)] (1 - t)).NeBot := nhdsWithin_neBot_of_mem hz
    have hdne : ∀ᶠ d : ℝ in 𝓝 4, |d - 4| ≤ δ := by
      filter_upwards [Metric.ball_mem_nhds (4 : ℝ) hδ] with d hd
      exact (show |d - 4| < δ from hd).le
    have hzEnd : ∀ᶠ z in 𝓝[Set.Iic (1 : ℝ)] (1 - t), z ∈ Set.Iio (1 - 8 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 1 - t < 1 - 8 by linarith))
    have hzne : ∀ᶠ z in 𝓝[Set.Iic (1 : ℝ)] (1 - t), 8 < 1 - z := hzEnd.mono fun z hz' => by
      change z < 1 - 8 at hz'
      linarith
    have hdom : ∀ᶠ y : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Set.Iic 1] (1 - t),
        ∀ x ∈ orth (Fin (Dim P k κ')), |dens y.1 y.2 x| ≤ |g x| := by
      filter_upwards [hdne.prod_mk hzne] with y hy x hx
      let r := 1 - y.2
      have hr : 8 < r := hy.2
      have hr₀ : 0 ≤ r := by linarith
      have he := hform y.1 r x
      rw [show 1 - r = y.2 by dsimp [r]; ring] at he
      rw [he]
      calc
        _ ≤ r ^ c * g x :=
          (abs_quadratic_kernel_le hr₀ (hR x hx)).trans (henv y.1 hy.1 r hr x hx)
        _ ≤ r ^ c * |g x| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ |g x| := mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith) (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    have hLim := (tendsto_val_square P k _ _ _ B (idx _ κ) (Set.Iic 1) (1 - t)
      (fun x => |g x|) toFour hlabel hz (fun d z hi _ hz => hfine d z hi hz)
      hbase hg.abs hdom inferInstance nhdsWithin_le_nhds toFour_irr).2
    have hInt : (∫ x in orth (Fin (Dim P k κ')), dens 4 (1 - t) x) = Fint t :=
      integral_congr_ae (Eventually.of_forall (hform 4 t))
    change Tendsto _ _
      (𝓝 (((∫ x in orth (Fin (Dim P k κ')), dens 4 (1 - t) x) : ℝ) : ℂ)) at hLim
    rw [hInt] at hLim
    have hF' := hF t ht₀
    simp only [IsLim, Prob.packVal_eq (show (P.sec k).K = K from hK) hk] at hF'
    exact Complex.ofReal_injective (tendsto_nhds_unique hF' hLim)
  intro n
  obtain ⟨C, hC⟩ := hLap n
  exact ⟨C, fun t ht => (theta_eq hEq n ht).symm ▸ hC t ht⟩

/-- **The rate at infinity** for any function giving the joint limits for `t > 0`. Under the
family and shell conditions, the check gives a bound for each Euler derivative. -/
theorem far_rate_square :
    ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R κ den q b : ℕ)
      (cr cv cw : List (ℕ × List (ℕ × ℤ))), Fam L secs k K D R κ →
      (⟨L, -1, 0, secs.map (noExt L)⟩ : Prob).Shell k 0 D →
      farSquare ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ den q b cr cv cw = true →
      Far ⟨L, 0, -1, secs⟩ K κ q den := by
  intro L secs k K D R κ den q b cr cv cw hf hs hc
  let P : Prob := ⟨L, 0, -1, secs⟩
  simp only [farSquare, Bool.and_eq_true, Nat.beq_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hv⟩, hw⟩, hcv⟩, hcw⟩, hcr⟩, hwt⟩, hok⟩ := hc
  obtain ⟨hl', hd, hn⟩ := square_line_checks hl
  have hok' := far_ok_of_line_digits hd hok
  obtain ⟨B, hB, ha, hlabel⟩ := integral_square_label (P := P) hl' hn
  have hbase := selected_base (P := P) hl' hf.rank hok'
  have hgeo (x : X P k (κ + 16 ^ b)) (hx : x ∈ orth (Fin (Dim P k (κ + 16 ^ b)))) :=
    selected_geometry hf.shell hbase hx
  obtain ⟨δ, hδ, g, hg, henv⟩ :=
    square_circuit_envelope (P := P) hs hf.b hl' hf.rank hok' hcr hwt hv hw hcv hcw hgeo
  exact far_square_of_envelope rfl rfl hf.shell.shell.line hf.b hf.fine hf.hK hf.hk ha
    (hB ▸ hl') hlabel hbase (fun x hx => (hgeo x hx).2) hδ hg (hB ▸ henv)

end

end QED.FourLoop.Ends

end
