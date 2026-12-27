/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerSingle
public import QED.FourLoop.SetOneD.Num.InnerOne
public import QED.FourLoop.SetOneD.Num.TableInsert
public import QED.FourLoop.SetOneD.Num.TableValue
import QED.FourLoop.SetOneD.Num.InnerOneLeg
import QED.FourLoop.SetOneD.Num.InnerOneMass
import QED.FourLoop.SetOneD.Num.InnerTurn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The two terms of the tables with one photon in the dimension `d`

* `one_zero`: term 0 of the table of a word, integrated over the five lines, is the loop of the
  word;
* `one_first`: the sum over the twelve words of term 1 is given by loops without photon;
* `photon_gamma`: the integral over the photon.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.FourLoop.Nested QED.WickModel
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (Valued LineDeriv merged only)

noncomputable section

variable {d s : ℝ} {S : Data} {k : ℕ} {T : Term}

/-! ### The integral over the photon -/

/-- **The integral over the photon.** -/
theorem photon_gamma (h4 : d < 4) :
    HasInt (photon d) (2 * loopGamma d / (4 - d)) := by
  refine (gamma_moment (q := 2 - d / 2) (b := 1) (by linarith) one_pos).congr (fun T hT => ?_) ?_
  · rw [photon, power, (power_shift hT d).1, one_mul, mul_comm]
  · have h : 4 - d ≠ 0 := by linarith
    have h' : 2 - d / 2 ≠ 0 := by linarith
    rw [(gamma_steps h4).1, Real.one_rpow, mul_one, div_eq_div_iff h' h]
    ring

/-! ### A term as a loop -/

/-- Six lines, the last of which is one. -/
def sixth (α : Fin 5 → ℝ) : Fin 6 → ℝ := ![α 0, α 1, α 2, α 3, α 4, 1]

theorem liftPoint_cons (a : ℝ) (α : Fin 5 → ℝ) :
    liftPoint (Fin.cons a α : Fin 6 → ℝ) = ((a, 1), sixth α) := rfl

theorem cons_mem {a : ℝ} (ha : 0 < a) {α : Fin 5 → ℝ} (hα : α ∈ posT 5) :
    (Fin.cons a α : Fin 6 → ℝ) ∈ posT 6 := fun i => by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ha
  · exact hα i

/-- **The integral of the piece of a term of a table with one photon** over the five lines. -/
theorem one_valued (hS : sevenOK S = true) (h : TermForm d (lift S) k T) {a v : ℝ} (ha : 0 < a)
    (hs : 0 < s)
    (hv : Valued (fun α => ((T.loops a 1 (sixth α)).map fun W => W.1 * W.2.part d s).sum) v) :
    ∫ α in posT 5, pieceAt (only S k) d s (Fin.cons a α : Fin 6 → ℝ) =
      Real.exp (-T.inside a 1) * v / s := by
  have e : ∀ α ∈ posT 5, pieceAt (only S k) d s (Fin.cons a α : Fin 6 → ℝ) =
      Real.exp (-T.inside a 1) *
        ((T.loops a 1 (sixth α)).map fun W => W.1 * W.2.part d s).sum / s := fun α hα => by
    have e1 : ∫ u in (0 : ℝ)..s, (s - u) *
        ((only S k).dens d (Electron.Fan.point (Fin.cons a α : Fin 6 → ℝ) √u)).re =
          8 * T.sum (fun W => W.part d s) ((a, 1), sixth α) := by
      rw [Term.sum, mul_left_comm, ← (loops_integral _ s).2,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (.of_forall fun u hu => ?_)
      rw [uIoc_of_le hs.le] at hu
      rw [oneForm_of hS h (cons_mem ha hα) (Real.sqrt_pos.mpr hu.1), Real.sq_sqrt hu.1.le,
        liftPoint_cons, Term.sum]
      ring
    rw [pieceAt, e1, mul_div_mul_left _ _ (by norm_num), Term.sum]
  rw [setIntegral_congr_fun (measurableSet_posT 5) e, integral_div, integral_const_mul, hv.2]

section Kinds

variable (hS : sevenOK S = true) (hs : 0 < s) (h2 : 2 < d) (h4 : d ≤ 4) {a : ℝ} (ha : 0 < a)

include hS hs h2 h4 ha

/-- Term 0 is the loop of the word. -/
theorem word_one (h : TermForm d (lift S) 0 T) {l : List (Letter 1)} (hl : l ∈ loopWords 1 1)
    (hi : T.inside a 1 = 0)
    (hv : ∀ α, ((T.loops a 1 (sixth α)).map fun W => W.1 * W.2.part d s).sum =
      loopPart d l (traceTable l) ![a] s α) :
    ∫ α in posT 5, pieceAt (only S 0) d s (Fin.cons a α : Fin 6 → ℝ) =
      wordInt d 5 l ![a] s / s := by
  rw [one_valued hS h ha hs ((mass_valued (by linarith) h4 hl ha hs).congr hv), hi, neg_zero,
    Real.exp_zero, one_mul]

/-- **A self-energy with the photon in the line `b`.** -/
theorem mark_one (h : TermForm d (lift S) 1 T) {l w : List (Letter 0)} (hl : l ∈ loopWords 0 2)
    (hw : w ∈ loopWords 0 1) (b : Fin 5) (c : Fin 4 → Fin 5)
    (hc : Function.Bijective (Sum.elim ![b] c)) (i : Fin 4) (j : Fin 3) (hi : T.inside a 1 = a)
    (hv : ∀ α, ((T.loops a 1 (sixth α)).map fun W => W.1 * W.2.part d s).sum =
      markWeight d a (α b) * loopPart d l (traceTable l) ![] s (fun q => α (c q)) +
        waveWeight d a (α b) * loopPart d w (cutTable (Fin.castLE (by norm_num) j) (traceTable w))
          ![] s (merged i j fun q => α (c q))) :
    ∫ α in posT 5, pieceAt (only S 1) d s (Fin.cons a α : Fin 6 → ℝ) =
      photon d a * ((markOne d * wordInt d 4 l ![] s - waveOne d * wordInt d 3 w ![] s) / s) := by
  have h0 : 0 < d := by linarith
  rw [one_valued hS h ha hs (((mass_valued_two h0 h4 hl hs).markD h2 ha b c hc fun _ => rfl).add
    (((single_line h0 h4 hw hs j).valued i).waveD h2 ha b c hc fun _ => rfl) |>.congr hv), hi,
    photon]
  ring

/-- **A vertex with the photon between the lines `b` and `b'`.** -/
theorem vertex_one (h : TermForm d (lift S) 1 T) {w : List (Letter 0)} (hw : w ∈ loopWords 0 1)
    (b b' : Fin 5) (c : Fin 3 → Fin 5) (hc : Function.Bijective (Sum.elim ![b, b'] c))
    (hi : T.inside a 1 = a)
    (hv : ∀ α, ((T.loops a 1 (sixth α)).map fun W => W.1 * W.2.part d s).sum =
      vertexWeight d a (α b + α b') * loopPart d w (traceTable w) ![] s fun q => α (c q)) :
    ∫ α in posT 5, pieceAt (only S 1) d s (Fin.cons a α : Fin 6 → ℝ) =
      photon d a * (waveOne d * wordInt d 3 w ![] s / s) := by
  have h0 : 0 < d := by linarith
  rw [one_valued hS h ha hs (((Valued.of_integrable (single_line h0 h4 hw hs 0).int).vertexD h2 ha
    b b' c hc fun _ => rfl).congr hv), hi, photon]
  ring

/-- **An inner loop around the mass insertion**, with the lines `b` and `b'`. -/
theorem inside_one (h : TermForm d (lift S) 1 T) {w : List (Letter 0)} (hw : w ∈ loopWords 0 1)
    (b b' : Fin 5) (c : Fin 3 → Fin 5) (hc : Function.Bijective (Sum.elim ![b, b'] c))
    (hi : T.inside a 1 = a)
    (hv : ∀ α, ((T.loops a 1 (sixth α)).map fun W => W.1 * W.2.part d s).sum =
      insideWeight d a (α b + α b') * loopPart d w (traceTable w) ![] s fun q => α (c q)) :
    ∫ α in posT 5, pieceAt (only S 1) d s (Fin.cons a α : Fin 6 → ℝ) =
      photon d a * (insideOne d * wordInt d 3 w ![] s / s) := by
  have h0 : 0 < d := by linarith
  rw [one_valued hS h ha hs (((Valued.of_integrable (single_line h0 h4 hw hs 0).int).insideD h2 ha
    b b' c hc fun _ => rfl).congr hv), hi, photon]
  ring

end Kinds

/-! ### The twelve words -/

local notation "e₀" => Letter.leg (n := 0)
local notation "x₀" => Letter.mass (n := 0)

section Words

variable (hs : 0 < s) (h2 : 2 < d) (h4 : d ≤ 4) {a : ℝ} (ha : 0 < a)

include hs h2 h4 ha

theorem first_00113 : ∫ α in posT 5, pieceAt (only Electron.InD.D00113.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * ((markOne d * wordInt d 4 [e₀, x₀, x₀] ![] s - waveOne
        d * wordInt d 3 [e₀, x₀] ![] s) / s) :=
  mark_one (by decide +kernel) hs h2 h4 ha (W00113.term2 (by linarith)) (l := [e₀, x₀, x₀])
      (w := [e₀, x₀])
    (by decide) (by decide) 2 ![0, 1, 3, 4] (by decide) 2 1 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by
          fin_cases q <;> simp [merged, Fin.succAbove, sixth]))

theorem first_00131 : ∫ α in posT 5, pieceAt (only Electron.InD.D00131.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * (insideOne d * wordInt d 3 [e₀, x₀] ![] s / s) :=
  inside_one (by decide +kernel) hs h2 h4 ha (W00131.term2 (by linarith)) (w := [e₀, x₀])
    (by decide) 2 3 ![0, 1, 4] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem first_00311 : ∫ α in posT 5, pieceAt (only Electron.InD.D00311.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * ((markOne d * wordInt d 4 [e₀, x₀, x₀] ![] s - waveOne
        d * wordInt d 3 [e₀, x₀] ![] s) / s) :=
  mark_one (by decide +kernel) hs h2 h4 ha (W00311.term2 (by linarith)) (l := [e₀, x₀, x₀])
      (w := [e₀, x₀])
    (by decide) (by decide) 3 ![0, 1, 2, 4] (by decide) 3 2 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by
          fin_cases q <;> simp [merged, Fin.succAbove, sixth]))

theorem first_01013 : ∫ α in posT 5, pieceAt (only Electron.InD.D01013.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * (waveOne d * wordInt d 3 [e₀, x₀] ![] s / s) :=
  vertex_one (by decide +kernel) hs h2 h4 ha (W01013.term2 (by linarith)) (w := [e₀, x₀])
    (by decide) 1 2 ![0, 3, 4] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem first_01031 : ∫ α in posT 5, pieceAt (only Electron.InD.D01031.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * (waveOne d * wordInt d 3 [e₀, x₀] ![] s / s) :=
  vertex_one (by decide +kernel) hs h2 h4 ha (W01031.term2 (by linarith)) (w := [e₀, x₀])
    (by decide) 4 0 ![1, 2, 3] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem first_01103 : ∫ α in posT 5, pieceAt (only Electron.InD.D01103.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * ((markOne d * wordInt d 4 [x₀, e₀, x₀] ![] s - waveOne
        d * wordInt d 3 [e₀, x₀] ![] s) / s) :=
  mark_one (by decide +kernel) hs h2 h4 ha (W01103.term2 (by linarith)) (l := [x₀, e₀, x₀])
      (w := [e₀, x₀])
    (by decide) (by decide) 1 ![0, 2, 3, 4] (by decide) 1 0 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by
          fin_cases q <;> simp [merged, Fin.succAbove, sixth]))

theorem first_01130 : ∫ α in posT 5, pieceAt (only Electron.InD.D01130.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * ((markOne d * wordInt d 4 [x₀, x₀, e₀] ![] s - waveOne
        d * wordInt d 3 [x₀, e₀] ![] s) / s) :=
  mark_one (by decide +kernel) hs h2 h4 ha (W01130.term2 (by linarith)) (l := [x₀, x₀, e₀])
      (w := [x₀, e₀])
    (by decide) (by decide) 1 ![0, 2, 3, 4] (by decide) 1 0 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by
          fin_cases q <;> simp [merged, Fin.succAbove, sixth]))

theorem first_01301 : ∫ α in posT 5, pieceAt (only Electron.InD.D01301.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * (waveOne d * wordInt d 3 [x₀, e₀] ![] s / s) :=
  vertex_one (by decide +kernel) hs h2 h4 ha (W01301.term2 (by linarith)) (w := [x₀, e₀])
    (by decide) 4 0 ![1, 2, 3] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem first_01310 : ∫ α in posT 5, pieceAt (only Electron.InD.D01310.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * (insideOne d * wordInt d 3 [x₀, e₀] ![] s / s) :=
  inside_one (by decide +kernel) hs h2 h4 ha (W01310.term2 (by linarith)) (w := [x₀, e₀])
    (by decide) 1 2 ![0, 3, 4] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem first_03011 : ∫ α in posT 5, pieceAt (only Electron.InD.D03011.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * ((markOne d * wordInt d 4 [x₀, e₀, x₀] ![] s - waveOne
        d * wordInt d 3 [x₀, e₀] ![] s) / s) :=
  mark_one (by decide +kernel) hs h2 h4 ha (W03011.term2 (by linarith)) (l := [x₀, e₀, x₀])
      (w := [x₀, e₀])
    (by decide) (by decide) 3 ![0, 1, 2, 4] (by decide) 3 2 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by
          fin_cases q <;> simp [merged, Fin.succAbove, sixth]))

theorem first_03101 : ∫ α in posT 5, pieceAt (only Electron.InD.D03101.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * (waveOne d * wordInt d 3 [x₀, e₀] ![] s / s) :=
  vertex_one (by decide +kernel) hs h2 h4 ha (W03101.term2 (by linarith)) (w := [x₀, e₀])
    (by decide) 2 3 ![0, 1, 4] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem first_03110 : ∫ α in posT 5, pieceAt (only Electron.InD.D03110.data 1) d s
    (Fin.cons a α : Fin 6 → ℝ) = photon d a * ((markOne d * wordInt d 4 [x₀, x₀, e₀] ![] s - waveOne
        d * wordInt d 3 [x₀, e₀] ![] s) / s) :=
  mark_one (by decide +kernel) hs h2 h4 ha (W03110.term2 (by linarith)) (l := [x₀, x₀, e₀])
      (w := [x₀, e₀])
    (by decide) (by decide) 2 ![0, 1, 3, 4] (by decide) 2 1 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by
          fin_cases q <;> simp [merged, Fin.succAbove, sixth]))

/-- **Term 0 of the table of a word is the loop of the word**, after the integral over the lines. -/
theorem one_zero : ∀ l ∈ loopWords 1 1,
    ∫ α in posT 5, pieceAt (only (oneTableD l) 0) d s (Fin.cons a α : Fin 6 → ℝ) =
      wordInt d 5 l ![a] s / s := by
  intro l hl
  have h := Electron.oneWords l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have h0 : 0 < d := by linarith
  have key {S : Data} {T : Term} (hS : sevenOK S = true) (h : TermForm d (lift S) 0 T) :=
    word_one hS hs h2 h4 ha h hl
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key (S := Electron.InD.D00113.data) (by decide +kernel) (W00113.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D00131.data) (by decide +kernel) (W00131.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D00311.data) (by decide +kernel) (W00311.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D01013.data) (by decide +kernel) (W01013.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D01031.data) (by decide +kernel) (W01031.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D01103.data) (by decide +kernel) (W01103.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D01130.data) (by decide +kernel) (W01130.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D01301.data) (by decide +kernel) (W01301.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D01310.data) (by decide +kernel) (W01310.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D03011.data) (by decide +kernel) (W03011.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D03101.data) (by decide +kernel) (W03101.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl
  · exact key (S := Electron.InD.D03110.data) (by decide +kernel) (W03110.term1 h0) rfl fun α => by
      change 1 * _ + 0 = _
      rw [add_zero, one_mul]
      exact lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl

omit hs h2 h4 ha in
/-- The tables with one photon have two terms, and term 1 has the form of a weight times a loop. -/
theorem one_forms (h0 : 0 < d) : ∀ l ∈ loopWords 1 1, sevenOK (oneTableD l) = true ∧
    (oneTableD l).terms.length = 2 ∧ ∃ T, TermForm d (lift (oneTableD l)) 1 T := by
  intro l hl
  have h := Electron.oneWords l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, _, W00113.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W00131.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W00311.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W01013.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W01031.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W01103.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W01130.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W01301.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W01310.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W03011.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W03101.term2 h0⟩
  · exact ⟨by decide +kernel, by decide +kernel, _, W03110.term2 h0⟩

/-- **The sum over the twelve words of term 1**, after the integral over the lines. -/
theorem one_first : ∑ l ∈ loopWords 1 1,
    ∫ α in posT 5, pieceAt (only (oneTableD l) 1) d s (Fin.cons a α : Fin 6 → ℝ) =
      photon d a * (2 * markOne d * ((2 * wordInt d 4 [e₀, x₀, x₀] ![] s +
        wordInt d 4 [x₀, e₀, x₀] ![] s) / s - wordInt d 3 [e₀, x₀] ![] s / s)) := by
  rw [Electron.loopWords_one_one, List.sum_toFinset _ (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have key {l : List (Letter 1)} {S : Data} {v : ℝ} (hS : oneTableD l = S)
      (h : ∫ α in posT 5, pieceAt (only S 1) d s (Fin.cons a α : Fin 6 → ℝ) = photon d a * v) :
      ∫ α in posT 5, pieceAt (only (oneTableD l) 1) d s (Fin.cons a α : Fin 6 → ℝ) =
        photon d a * v := by
    rw [hS, h]
  have k00113 := key (l := [.leg, .light 0, .light 0, .mass]) rfl (first_00113 hs h2 h4 ha)
  have k00131 := key (l := [.leg, .light 0, .mass, .light 0]) rfl (first_00131 hs h2 h4 ha)
  have k00311 := key (l := [.leg, .mass, .light 0, .light 0]) rfl (first_00311 hs h2 h4 ha)
  have k01013 := key (l := [.light 0, .leg, .light 0, .mass]) rfl (first_01013 hs h2 h4 ha)
  have k01031 := key (l := [.light 0, .leg, .mass, .light 0]) rfl (first_01031 hs h2 h4 ha)
  have k01103 := key (l := [.light 0, .light 0, .leg, .mass]) rfl (first_01103 hs h2 h4 ha)
  have k01130 := key (l := [.light 0, .light 0, .mass, .leg]) rfl (first_01130 hs h2 h4 ha)
  have k01301 := key (l := [.light 0, .mass, .leg, .light 0]) rfl (first_01301 hs h2 h4 ha)
  have k01310 := key (l := [.light 0, .mass, .light 0, .leg]) rfl (first_01310 hs h2 h4 ha)
  have k03011 := key (l := [.mass, .leg, .light 0, .light 0]) rfl (first_03011 hs h2 h4 ha)
  have k03101 := key (l := [.mass, .light 0, .leg, .light 0]) rfl (first_03101 hs h2 h4 ha)
  have k03110 := key (l := [.mass, .light 0, .light 0, .leg]) rfl (first_03110 hs h2 h4 ha)
  have t₁ := mass_turn d s
  have t₂ := double_turn d s
  have hm : markOne d = -insideOne d + waveOne d := by rw [markOne, insideOne]
  rw [t₁] at k01130 k01301 k01310 k03011 k03101 k03110
  rw [t₂] at k01130 k03110
  linear_combination k00113 + k00131 + k00311 + k01013 + k01031 + k01103 + k01130 + k01301 + k01310
      + k03011 + k03101 + k03110 +
    2 * photon d a * (wordInt d 3 [e₀, x₀] ![] s / s) * hm

end Words

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
