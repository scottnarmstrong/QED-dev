/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerSplit
public import QED.FourLoop.SetOneD.Num.InnerWeight
public import QED.FourLoop.SetOneD.Num.TableWords
import QED.FourLoop.SetOneD.CopyIntegral
import QED.FourLoop.SetOneD.Num.InnerInsert
import QED.FourLoop.SetOneD.Num.InnerTermForms
import QED.FourLoop.SetOneD.Num.OneTermWords
import QED.FourLoop.SetOneD.Num.StartShiftBound
import QED.FourLoop.SetOneD.ValueTotal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The subtraction terms of the inner loops in the dimension `d`

`subtraction_int`: the tables with two photons and those with one photon are their terms of number
zero plus the loops with mass insertions, with the factors `shiftAt` and `rhoInt`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.FourLoop.Nested QED.WickModel
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (only classTable classCount singleTerms bothTerms)

noncomputable section

variable {d s : ℝ}

theorem dims_low (hd : d ∈ Dims) : 11 / 3 < d := by linarith [hd.1]

/-! ### One photon -/

/-- The sum of the loops with one photon and one insertion, as a function of the photon. -/
def wordSum (d s b : ℝ) : ℝ := ∑ l ∈ loopWords 1 1, wordInt d 5 l ![b] s

theorem one_cons (hd : d ∈ Dims) (hs : 0 < s) (k : ℕ) :
    IntegrableOn (fun a => ∑ l ∈ loopWords 1 1,
        ∫ α in posT 5, pieceAt (only (oneTableD l) k) d s (Fin.cons a α : Fin 6 → ℝ)) (Ioi 0) ∧
      ∑ l ∈ loopWords 1 1, tableInt 6 (only (oneTableD l) k) d s =
        ∫ a in Ioi (0 : ℝ), ∑ l ∈ loopWords 1 1,
          ∫ α in posT 5, pieceAt (only (oneTableD l) k) d s (Fin.cons a α : Fin 6 → ℝ) := by
  have h := fun l hl => (termsIntegrable d hd s hs).2 l hl k
  have i := fun l hl => (integrable_cons (h l hl)).integral_prod_left
  refine ⟨integrable_finsetSum _ i, ?_⟩
  rw [integral_finsetSum _ i]
  exact Finset.sum_congr rfl fun l hl => integral_cons (h l hl)

/-- The integral of the loops with one photon over the photon. -/
theorem wordSum_int (hd : d ∈ Dims) (hs : 0 < s) : IntegrableOn (fun b => wordSum d s b / s) (Ioi 0)
    ∧
    ∫ b in Ioi (0 : ℝ), wordSum d s b / s =
      ∑ l ∈ loopWords 1 1, tableInt 6 (only (oneTableD l) 0) d s := by
  have h3 := dims_low hd
  have e : ∀ a ∈ Ioi (0 : ℝ), ∑ l ∈ loopWords 1 1,
      ∫ α in posT 5, pieceAt (only (oneTableD l) 0) d s (Fin.cons a α : Fin 6 → ℝ) =
        wordSum d s a / s := fun a ha => by
    rw [wordSum, Finset.sum_div]
    exact Finset.sum_congr rfl fun l hl => one_zero hs (by linarith) hd.2.1.le ha l hl
  obtain ⟨h1, h2⟩ := one_cons hd hs 0
  exact ⟨h1.congr_fun e measurableSet_Ioi, by
    rw [h2, setIntegral_congr_fun measurableSet_Ioi e]⟩

/-- The three loops without photon. -/
theorem loops_none (h4 : d < 4) (hs : 0 < s) :
    wordInt (n := 0) d 3 [.leg, .mass] ![] s / s = -(3 / 2) * (loopGamma d * insertOne d s) ∧
      (2 * wordInt (n := 0) d 4 [.leg, .mass, .mass] ![] s +
        wordInt (n := 0) d 4 [.mass, .leg, .mass] ![] s) / s =
          3 * (loopGamma d * insertTwo d s) := ⟨mass_insert h4 hs, double_insert h4 hs⟩

/-- The number of a self-energy after the integral over its photon. -/
theorem mark_gamma (h3 : 3 < d) (h4 : d < 4) :
    markOne d * (2 * loopGamma d / (4 - d)) = 4 * shiftAt d * loopGamma d := by
  have h1 : 4 - d ≠ 0 := by linarith
  have h2 : d - 2 ≠ 0 := by linarith
  have h5 : d ≠ 0 := by linarith
  rw [markOne, waveOne, shiftAt]
  field_simp
  ring

/-- **The tables with one photon.** -/
theorem one_subtraction (hd : d ∈ Dims) (hs : 0 < s) :
    photonOne oneTableD id d s = photonOne oneTableD (only · 0) d s +
      shiftAt d * (2 * insertTwo d s + insertOne d s) := by
  have h3 := dims_low hd
  have h4 := hd.2.1
  have hG : loopGamma d ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have split : ∀ l ∈ loopWords 1 1, tableInt 6 (oneTableD l) d s =
      tableInt 6 (only (oneTableD l) 0) d s + tableInt 6 (only (oneTableD l) 1) d s := by
    intro l hl
    obtain ⟨K, hK⟩ := oneMajor l hl
    obtain ⟨h7, h2, T, hT⟩ := one_forms (d := d) (by linarith) l hl
    rw [tableInt_split hK (dims_near hd) hs (m := 1) h2 (fun k hk α hα => ?_)
      fun k => (termsIntegrable d hd s hs).2 l hl k, Finset.sum_range_one]
    obtain rfl : k = 0 := by omega
    have i := (loops_integral (d := d) (T.loops (liftPoint α).1.1 (liftPoint α).1.2
      (liftPoint α).2) s).1
    refine (i.const_mul (Real.exp (-T.inside (liftPoint α).1.1 (liftPoint α).1.2))).congr
      fun u hu => ?_
    rw [uIoc_of_le hs.le] at hu
    rw [zero_add, oneForm_of h7 hT hα (Real.sqrt_pos.mpr hu.1), Real.sq_sqrt hu.1.le, Term.sum]
    ring
  have first : ∑ l ∈ loopWords 1 1, tableInt 6 (only (oneTableD l) 1) d s =
      12 * loopGamma d ^ 2 * (shiftAt d * (2 * insertTwo d s + insertOne d s)) := by
    obtain ⟨e1, e2⟩ := loops_none h4 hs
    rw [(one_cons hd hs 1).2, setIntegral_congr_fun measurableSet_Ioi fun a ha =>
      one_first hs (by linarith) h4.le ha, integral_mul_const, (photon_gamma h4).2, e1, e2]
    linear_combination 2 * (3 * (loopGamma d * insertTwo d s) -
      -(3 / 2) * (loopGamma d * insertOne d s)) * mark_gamma (d := d) (by linarith) h4
  simp only [photonOne, id]
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, first]
  field_simp

/-! ### Two photons -/

theorem pair_add {f g : ℝ × ℝ → ℝ} (hf : IntegrableOn f quadrant) (hg : IntegrableOn g quadrant) :
    IntegrableOn (fun t => f t + g t) quadrant ∧
      ∫ t in quadrant, (f t + g t) = (∫ t in quadrant, f t) + ∫ t in quadrant, g t :=
  ⟨hf.add hg, integral_add hf hg⟩

/-- The weight of both photons in one inner loop is integrable. -/
theorem mark_photons (h3 : 11 / 3 < d) (h4 : d < 4) :
    IntegrableOn (fun t : ℝ × ℝ => Real.exp (-(t.1 + t.2)) * markTotal d t.1 t.2) quadrant := by
  have hp := photon_gamma h4
  have h := ((crossed_photons h3 h4).add (nested_photons (by linarith) h4)).sub
    ((Copies.quadrant_mul hp.1 hp.1).1.const_mul (64 * (d - 1) ^ 2 / (d ^ 2 * (d - 2) ^ 2)))
  refine IntegrableOn.congr_fun h (fun t ht => ?_) Copies.quadrant_measurable
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [markTotal_eq h3 h4 ht.1 ht.2, photon, photon, power, power, neg_add, Real.exp_add]
  ring

/-- The integral over the photons of the terms in which every inner loop contains one photon. -/
theorem single_photons (hd : d ∈ Dims) (hs : 0 < s) :
    ∫ t in quadrant, groupSum d singleTerms t s =
      8 * shiftAt d * loopGamma d * ∑ l ∈ loopWords 1 1, tableInt 6 (only (oneTableD l) 0) d s +
        96 * shiftAt d ^ 2 * loopGamma d ^ 3 * insertTwo d s +
          6 * markOne d * waveOne d * (2 * loopGamma d / (4 - d)) ^ 2 *
            (loopGamma d * insertOne d s) := by
  have h3 := dims_low hd
  have h4 := hd.2.1
  have hp := photon_gamma h4
  have hw := wordSum_int hd hs
  obtain ⟨e1, e2⟩ := loops_none h4 hs
  have a1 := Copies.quadrant_mul hp.1 hw.1
  have a2 := Copies.quadrant_mul hw.1 hp.1
  have a3 := Copies.quadrant_mul hp.1 hp.1
  rw [hp.2, hw.2] at a1 a2
  rw [hp.2] at a3
  have e : ∀ t ∈ quadrant, groupSum d singleTerms t s =
      markOne d * (photon d t.1 * (wordSum d s t.2 / s) + wordSum d s t.1 / s * photon d t.2) +
        (2 * markOne d ^ 2 * (3 * (loopGamma d * insertTwo d s)) - 4 * markOne d * waveOne d *
          (-(3 / 2) * (loopGamma d * insertOne d s))) * (photon d t.1 * photon d t.2) :=
      fun t ht => by
    rw [single_sum (termForms (by linarith)) (by linarith) h4.le t ht s hs, ← e1, ← e2, wordSum,
      wordSum]
    ring
  rw [setIntegral_congr_fun Copies.quadrant_measurable e,
    (pair_add ((pair_add a1.1 a2.1).1.const_mul _) (a3.1.const_mul _)).2, integral_const_mul,
    integral_const_mul, (pair_add a1.1 a2.1).2, a1.2, a2.2, a3.2]
  have hm := mark_gamma (d := d) (by linarith) h4
  generalize 2 * loopGamma d / (4 - d) = g at hm ⊢
  linear_combination (2 * ∑ l ∈ loopWords 1 1, tableInt 6 (only (oneTableD l) 0) d s +
    6 * loopGamma d * insertTwo d s * (markOne d * g + 4 * shiftAt d * loopGamma d)) * hm

/-- The integral over the photons of the terms with an inner loop that contains both photons. -/
theorem both_photons (hd : d ∈ Dims) (hs : 0 < s) :
    ∫ t in quadrant, groupSum d bothTerms t s =
      -(6 * (∫ t in quadrant, Real.exp (-(t.1 + t.2)) * markTotal d t.1 t.2) +
        12 * markOne d * waveOne d * (2 * loopGamma d / (4 - d)) ^ 2) *
          (loopGamma d * insertOne d s) := by
  have h3 := dims_low hd
  have h4 := hd.2.1
  have hp := photon_gamma h4
  obtain ⟨e1, -⟩ := loops_none h4 hs
  have a1 := mark_photons h3 h4
  have a2 := Euclid.quadrant_swap a1
  have a3 := Copies.quadrant_mul hp.1 hp.1
  rw [hp.2] at a3
  have e : ∀ t ∈ quadrant, groupSum d bothTerms t s =
      (2 * (Real.exp (-(t.1 + t.2)) * markTotal d t.1 t.2 +
        Real.exp (-(t.swap.1 + t.swap.2)) * markTotal d t.swap.1 t.swap.2) +
          8 * markOne d * waveOne d * (photon d t.1 * photon d t.2)) *
            (-(3 / 2) * (loopGamma d * insertOne d s)) := fun t ht => by
    rw [both_sum (termForms (by linarith)) h3 h4 ht hs, ← e1, photon, photon, Prod.fst_swap,
      Prod.snd_swap, add_comm t.2 t.1, neg_add, Real.exp_add]
    ring
  rw [setIntegral_congr_fun Copies.quadrant_measurable e, integral_mul_const,
    (pair_add ((pair_add a1 a2.1).1.const_mul _) (a3.1.const_mul _)).2, integral_const_mul,
    integral_const_mul, (pair_add a1 a2.1).2, a2.2, a3.2]
  ring

/-- **The tables with two photons.** -/
theorem two_subtraction (hd : d ∈ Dims) (hs : 0 < s) :
    photonTwo id d s = photonTwo (only · 0) d s + shiftAt d * photonOne oneTableD (only · 0) d s +
      shiftAt d ^ 2 * insertTwo d s + rhoInt d * insertOne d s := by
  have h3 := dims_low hd
  have h4 := hd.2.1
  have hG : loopGamma d ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hT := termForms (d := d) (by linarith)
  have hI := (termsIntegrable d hd s hs).1
  have split (i : Fin 8) : tableInt 8 (classTable i) d s =
      tableInt 8 (only (classTable i) 0) d s +
        ((singleTerms i).map fun k => tableInt 8 (only (classTable i) k) d s).sum +
          ((bothTerms i).map fun k => tableInt 8 (only (classTable i) k) d s).sum := by
    obtain ⟨K, hK⟩ := twoMajors i
    have hm : (classTable i).terms.length = (subTerms d i).length + 1 := by
      fin_cases i <;> rfl
    have hl : (subTerms d i).length = (Electron.subTerms i).length := by
      fin_cases i <;> rfl
    rw [tableInt_split hK (dims_near hd) hs hm
      (fun k hk α hα => two_interval (hT i k hk) hs hα) (hI i), add_assoc, ← List.sum_append,
      ← List.map_append, ((Electron.terms_split i).map _).sum_eq, hl, List.map_map]
    rfl
  obtain ⟨j1, k1⟩ := group_integral hI singleTerms
  obtain ⟨j2, k2⟩ := group_integral hI bothTerms
  rw [single_photons hd hs] at k1
  rw [both_photons hd hs] at k2
  simp only [photonTwo, photonOne, id, split, mul_add, Finset.sum_add_distrib]
  have hq : markOne d * waveOne d * (2 * loopGamma d / (4 - d)) ^ 2 =
      16 * shiftAt d * loopGamma d ^ 2 * ((d - 2) / (d * (4 - d))) := by
    have hw : waveOne d * (2 * loopGamma d / (4 - d)) =
        4 * loopGamma d * ((d - 2) / (d * (4 - d))) := by
      have h1 : 4 - d ≠ 0 := by linarith
      have h5 : d ≠ 0 := by linarith
      rw [waveOne]
      field_simp
      ring
    rw [sq, mul_mul_mul_comm, mark_gamma (by linarith) h4, hw]
    ring
  rw [rhoInt]
  generalize (d - 2) / (d * (4 - d)) = r at hq ⊢
  generalize 2 * loopGamma d / (4 - d) = g at hq k1 k2
  generalize ∑ i, (classCount i : ℝ) *
    ((singleTerms i).map fun k => tableInt 8 (only (classTable i) k) d s).sum = X at k1 ⊢
  generalize ∑ i, (classCount i : ℝ) *
    ((bothTerms i).map fun k => tableInt 8 (only (classTable i) k) d s).sum = Y at k2 ⊢
  generalize ∫ t in quadrant, Real.exp (-(t.1 + t.2)) * markTotal d t.1 t.2 = J at k2 ⊢
  field_simp
  linear_combination -96 * (k1 + k2) - 576 * loopGamma d * insertOne d s * hq

/-- **The subtraction terms of the inner loops** in the dimension `d`, with the factor `rhoInt`. -/
theorem subtraction_int : Subtraction oneTableD rhoInt := fun _ hd _ hs =>
  ⟨two_subtraction hd hs, one_subtraction hd hs⟩

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
