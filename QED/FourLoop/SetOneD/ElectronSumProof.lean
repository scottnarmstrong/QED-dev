/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronSum
public import QED.FourLoop.SetOneD.ElectronPieceBound
import QED.FourLoop.SetOneD.ElectronLink001122
import QED.FourLoop.SetOneD.ElectronLink001212
import QED.FourLoop.SetOneD.ElectronLink001221
import QED.FourLoop.SetOneD.ElectronLink010122
import QED.FourLoop.SetOneD.ElectronLink010212
import QED.FourLoop.SetOneD.ElectronLink011022
import QED.FourLoop.SetOneD.ElectronLink012012
import QED.FourLoop.SetOneD.ElectronLink012021
import QED.FourLoop.SetOneD.ElectronSubtract
import QED.FourLoop.SetOneD.ElectronValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The loops with two photons without their singular parts as the sum of 16 pieces

`pieceSum_of`: `PieceSum φ` follows from the symmetry of the words, `MoveStatement`, the majorants
of the 8 tables, `TableBound K`, and `InnerLink φ`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine QED.FourLoop.Nested
open QED.ThreeLoopE
open QED.ThreeLoopE.SetEPC (pMaj)
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### The words of the classes -/

theorem classWord_mem (i : Fin 8) : classWord i ∈ loopWords 2 0 := by
  revert i
  decide +kernel

/-- Term 0 of the table of a class is its word. -/
theorem classLink (i : Fin 8) : LinkA (classTable i) (classWord i) := by
  fin_cases i
  · exact W001122.linkA
  · exact W001212.linkA
  · exact W001221.linkA
  · exact W010122.linkA
  · exact W010212.linkA
  · exact W011022.linkA
  · exact W012012.linkA
  · exact W012021.linkA

theorem class_terms (i : Fin 8) :
    (classTable i).terms = (classTable i).tm 0 :: (inner (classTable i)).terms := by
  fin_cases i <;> rfl

/-- Every move of the word of a class is a word with two photons, and every word is reached
`4 / classCount` times. -/
theorem class_count : (∀ i, ∀ g : Move, g.word (classWord i) ∈ loopWords 2 0) ∧
    ∀ l ∈ loopWords 2 0, ∑ i, classCount i *
      (Finset.univ.filter fun g : Move => g.word (classWord i) = l).card = 4 := by
  constructor <;> decide +kernel

/-- A sum over the words as a sum over the classes and the moves. -/
theorem sum_words (h : List (Letter 2) → ℝ) : ∑ l ∈ loopWords 2 0, h l =
    ∑ i, (classCount i : ℝ) / 4 * ∑ g : Move, h (g.word (classWord i)) := by
  have e (i : Fin 8) : ∑ g : Move, h (g.word (classWord i)) = ∑ l ∈ loopWords 2 0,
      ((Finset.univ.filter fun g : Move => g.word (classWord i) = l).card : ℝ) * h l := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := loopWords 2 0)
      (g := fun g : Move => g.word (classWord i)) fun g _ => class_count.1 i g]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_congr rfl fun g hg => congrArg h (Finset.mem_filter.mp hg).2, Finset.sum_const,
      nsmul_eq_mul]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h1 : (∑ i, (classCount i : ℝ) *
      ((Finset.univ.filter fun g : Move => g.word (classWord i) = l).card : ℝ)) = 4 := by
    exact_mod_cast class_count.2 l hl
  calc h l = (∑ i, (classCount i : ℝ) *
        ((Finset.univ.filter fun g : Move => g.word (classWord i) = l).card : ℝ)) / 4 * h l := by
        rw [h1]
        ring
    _ = _ := by
        rw [Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- A sum over the moves of a function of the exchange of the photons. -/
theorem sum_moves (a b : ℝ) : ∑ g : Move, (if g.swap = true then b else a) = 4 * (a + b) := by
  have h1 : (Finset.univ.filter fun g : Move => g.swap = true).card = 4 := by decide +kernel
  have h2 : (Finset.univ.filter fun g : Move => ¬g.swap = true).card = 4 := by decide +kernel
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h1, h2]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-! ### Permuted electron parameters -/

theorem integral_perm (σ : Equiv.Perm (Fin 6)) (f : (Fin 6 → ℝ) → ℝ) :
    ∫ α in posT 6, f (α ∘ σ) = ∫ α in posT 6, f α := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin 6 => ℝ) σ.symm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin 6 => ℝ) σ.symm : (Fin 6 → ℝ) → Fin 6 → ℝ) =
      fun α => α ∘ σ := by
    funext α i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin 6 => ℝ) σ.symm α (σ i)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  have h1 := h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f (posT 6)
  rw [e] at h1
  have h2 : (fun α : Fin 6 → ℝ => α ∘ σ) ⁻¹' posT 6 = posT 6 := by
    ext α
    refine ⟨fun (h : ∀ i, 0 < α (σ i)) i => ?_, fun (h : ∀ i, 0 < α i) i => h (σ i)⟩
    simpa using h (σ.symm i)
  rw [h2] at h1
  exact h1

theorem photon_pos {t : ℝ × ℝ} (ht : t ∈ quadrant) (i : Fin 2) :
    0 < (![t.1, t.2] : Fin 2 → ℝ) i := by
  fin_cases i
  · exact ht.1
  · exact ht.2

/-- The integral of a word is that of the word of its class, with exchanged photons if the move
exchanges them. -/
theorem move_integral (hm : MoveStatement) (i : Fin 8) (g : Move) {t : ℝ × ℝ} (ht : t ∈ quadrant)
    (s : ℝ) : ∫ α in posT 6, wordRest (g.word (classWord i)) ![t.1, t.2] s α =
      if g.swap = true then ∫ α in posT 6, wordRest (classWord i) ![t.swap.1, t.swap.2] s α
      else ∫ α in posT 6, wordRest (classWord i) ![t.1, t.2] s α := by
  have h := (hm _ (classWord_mem i) g).2
  rw [← integral_perm (g.line (classWord i))]
  have key (u : ℝ × ℝ) (hu : u ∈ quadrant) (e : ![u.1, u.2] ∘ g.photon = ![t.1, t.2]) :
      ∫ α in posT 6, wordRest (g.word (classWord i)) ![t.1, t.2] s (α ∘ g.line (classWord i)) =
        ∫ α in posT 6, wordRest (classWord i) ![u.1, u.2] s α := by
    refine setIntegral_congr_fun (measurableSet_posT 6) fun α hα => ?_
    simp only [wordRest]
    rw [← e, h.rate _ α (photon_pos hu) hα, funext (h.coeff _ α (photon_pos hu) hα)]
  split
  · next hs =>
    refine key t.swap ⟨ht.2, ht.1⟩ (funext fun j => ?_)
    rw [Move.photon, ite_eq_left hs]
    fin_cases j <;> rfl
  · next hs =>
    refine key t ht (funext fun j => ?_)
    rw [Move.photon, ite_eq_right hs]
    rfl

/-! ### Integrability -/

theorem rest_integrable {l : List (Letter 2)} (hl : l ∈ loopWords 2 0) {t : ℝ × ℝ}
    (ht : t ∈ quadrant) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (wordRest l ![t.1, t.2] s) (posT 6) := by
  have h0 := coeff_integrable hl (photon_pos ht) (j := 0) (by norm_num)
  have h1 := coeff_integrable hl (photon_pos ht) (j := 1) le_rfl
  have hd := wordDensity_integrable hl (photon_pos ht) √s
  have e : wordRest l ![t.1, t.2] s = fun α => wordDensity l ![t.1, t.2] √s α -
      wordRate l ![t.1, t.2] α ^ 0 * wordCoeff l ![t.1, t.2] α 0 -
      s * (wordRate l ![t.1, t.2] α ^ 0 * wordCoeff l ![t.1, t.2] α 1 -
        wordRate l ![t.1, t.2] α ^ 1 * wordCoeff l ![t.1, t.2] α 0) := by
    funext α
    rw [wordRest, expRest_eq, wordDensity_curve, Real.sq_sqrt hs.le, expSlope]
    ring
  rw [e]
  exact (hd.sub (h0 0)).sub (((h0 1).sub (h1 0)).const_mul s)

theorem major_section (t : ℝ × ℝ) :
    IntegrableOn (fun α => rayMajor 6 (1 / 34) (t, α)) (posT 6) := by
  simp only [rayMajor]
  refine Integrable.const_mul ?_ _
  rw [posT_measure]
  exact Integrable.fintype_prod (f := fun _ x => logMajor (1 / 34) x)
    fun _ => logMajor_integrable (by norm_num)

section Piece

variable {S : Data} {K : ℝ}
  (hK : ∀ α : Fin 9 → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj (1 / 34) α)

include hK

theorem piece_integrable (h0 : 0 ≤ K) {t : ℝ × ℝ} (ht : t ∈ quadrant) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun α => piece S s (t, α)) (posT 6) := by
  refine ((major_section t).const_mul (K / 6 * √s)).mono'
    ((piece_measurable S hs).comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_posT 6)] with α hα
  exact piece_sqrt hK h0 (p := (t, α)) ⟨ht, hα⟩ hs

/-- The piece of a table is the word of term 0 plus the piece of the other terms. -/
theorem piece_split (h0 : 0 ≤ K) {l : List (Letter 2)} (hl : LinkA S l)
    (hS : S.terms = S.tm 0 :: (inner S).terms) {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6)
    {s : ℝ} (hs : 0 < s) :
    piece S s p = wordRest l ![p.1.1, p.1.2] s p.2 / s + piece (inner S) s p := by
  have hd (y : ℝ) : (S.dens 4 (nine p y)).re =
      ((only S 0).dens 4 (nine p y)).re + ((inner S).dens 4 (nine p y)).re := by
    have e : S.dens 4 (nine p y) =
        (∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1)) *
          ((S.tm 0 :: (inner S).terms).map fun X => S.tval X 4 (ThmR.ext (nine p y))).sum := by
      rw [← hS]
      rfl
    have e1 : (only S 0).dens 4 (nine p y) =
        (∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1)) *
          S.tval (S.tm 0) 4 (ThmR.ext (nine p y)) := by
      have : (only S 0).dens 4 (nine p y) =
          (∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1)) *
            ([S.tm 0].map fun X => S.tval X 4 (ThmR.ext (nine p y))).sum := rfl
      rw [this, List.map_singleton, List.sum_singleton]
    have e2 : (inner S).dens 4 (nine p y) =
        (∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1)) *
          ((inner S).terms.map fun X => S.tval X 4 (ThmR.ext (nine p y))).sum := rfl
    rw [e, e1, e2, List.map_cons, List.sum_cons, mul_add, Complex.add_re]
  have i1 := table_integrable hK h0 hp 0 s
  have i2 : IntervalIntegrable (fun u => ((only S 0).dens 4 (nine p √u)).re) volume 0 s := by
    have hc : Continuous (iteratedDeriv 2 (expCurve (wordRate l ![p.1.1, p.1.2] p.2)
        (wordCoeff l ![p.1.1, p.1.2] p.2))) :=
      (curve_smooth _ _).continuous_iteratedDeriv 2 (by simp)
    refine ((hc.const_mul 8).intervalIntegrable 0 s).congr fun u hu => ?_
    rw [uIoc_of_le hs.le] at hu
    have h1 := hl p hp √u (Real.sqrt_pos.mpr hu.1)
    rw [Real.sq_sqrt hu.1.le] at h1
    exact h1
  have i3 : IntervalIntegrable (fun u => ((inner S).dens 4 (nine p √u)).re) volume 0 s := by
    refine (i1.sub i2).congr fun u _ => ?_
    simp only [hd]
    ring
  have w : ContinuousOn (fun u => s - u) (uIcc 0 s) := by fun_prop
  rw [restStatement S l hl p hp s hs, piece, piece, piece, ← add_div,
    ← intervalIntegral.integral_add (i2.continuousOn_mul w) (i3.continuousOn_mul w)]
  simp only [hd, mul_add]

theorem pieceInt_split (h0 : 0 ≤ K) {l : List (Letter 2)} (hw : l ∈ loopWords 2 0)
    (hl : LinkA S l) (hS : S.terms = S.tm 0 :: (inner S).terms) {t : ℝ × ℝ} (ht : t ∈ quadrant)
    {s : ℝ} (hs : 0 < s) : pieceInt S t s =
      (∫ α in posT 6, wordRest l ![t.1, t.2] s α) / s + pieceInt (inner S) t s := by
  have e {α : Fin 6 → ℝ} (hα : α ∈ posT 6) := piece_split hK h0 hl hS (p := (t, α)) ⟨ht, hα⟩ hs
  have i1 := (rest_integrable hw ht hs).div_const s
  have i2 : IntegrableOn (fun α => piece (inner S) s (t, α)) (posT 6) := by
    refine ((piece_integrable hK h0 ht hs).sub i1).congr_fun (fun α hα => ?_)
      (measurableSet_posT 6)
    simp only [Pi.sub_apply, e hα]
    ring
  rw [pieceInt, pieceInt, ← integral_div, ← integral_add i1 i2]
  exact setIntegral_congr_fun (measurableSet_posT 6) fun α hα => e hα

end Piece

/-! ### The sum -/

theorem twoPart_classes (hm : MoveStatement) {t : ℝ × ℝ} (ht : t ∈ quadrant) {s : ℝ}
    (hs : 0 < s) : Copies.twoPart t s = 1 / 96 * ∑ i, (classCount i : ℝ) *
      ((∫ α in posT 6, wordRest (classWord i) ![t.1, t.2] s α) / s +
        (∫ α in posT 6, wordRest (classWord i) ![t.swap.1, t.swap.2] s α) / s) := by
  rw [Copies.twoPart, integral_const_mul,
    integral_finsetSum _ fun l hl => rest_integrable hl ht hs, sum_words]
  simp only [move_integral hm _ _ ht, sum_moves]
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The loops with two photons without their singular parts are the sum of the 16 pieces.** -/
theorem pieceSum_of {K : ℝ} {φ : ℝ → ℝ} (hm : MoveStatement) (hK : TableBound K)
    (hi : InnerLink φ) : PieceSum φ := by
  intro t ht s hs
  have h (i : Fin 8) {u : ℝ × ℝ} (hu : u ∈ quadrant) := pieceInt_split (hK.2 i) hK.1
    (classWord_mem i) (classLink i) (class_terms i) hu hs
  have h1 := hi t ht s hs
  have e : Copies.restTwo φ t s = Copies.twoPart t s +
      classSum (fun S t => pieceInt (inner S) t s) t := by
    rw [h1, Copies.restTwo]
    ring
  rw [e, twoPart_classes hm ht hs, classSum, classSum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i ht, h i (u := t.swap) ⟨ht.2, ht.1⟩]
  ring

end

end QED.FourLoop.QuenchedLoop.Electron
end
