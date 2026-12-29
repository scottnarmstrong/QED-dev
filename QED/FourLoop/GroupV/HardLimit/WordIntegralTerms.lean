/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.AllBlocks
public import QED.FourLoop.GroupV.HardLimit.SlowDecay
public import Mathlib.Data.List.GetD
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The integral of the limit over the lines: the terms of the hard blocks

The limit of the integrand of a word is a sum of terms (`limitIntegrand_eq_sum`). In each term the
factor of a block depends only on the lines inside the block, and the word that is left has the
lines between the blocks. This file has the preparations for the integral over all lines:

* `lineOfBlocksEquiv`: a line of the word is inside a block or between two blocks;
* `blockChoices`, `chosenBlock`, `chosenTerm`: a term is a choice for each block, because a block
  without other points leaves one unit point or two;
* `integral_prod_mul_list_sum`: the integral of such a sum is a sum of products of integrals;
* `IsSlowPart`: what is left of a block. The word that consists of these parts satisfies the
  conditions on words (`isClosedCovered_slowParts`, `hasClosedIndices_slowParts`);
* `padLengths`: the lengths of its lines, which are zero inside the parts.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

variable {N : ℕ}

namespace WordIntegral

/-- The blocks from a position on contain the points of the current block and of the rest of the
word. -/
theorem flatten_blocksFrom (S : Finset Photon) (p b v : PhotonWord) :
    (blocksFrom S p b v).flatten = b ++ v := by
  induction v generalizing p b with
  | nil => by_cases h : b = [] <;> simp [blocksFrom, h]
  | cons x v ih => simp only [blocksFrom]; split <;> simp [ih]

/-- A word is the concatenation of its blocks. -/
theorem flatten_hardBlocks (S : Finset Photon) (v : PhotonWord) : (hardBlocks S v).flatten = v := by
  simpa [hardBlocks] using flatten_blocksFrom S [] [] v

/-- A block has at least one point. -/
theorem ne_nil_of_mem_hardBlocks {S : Finset Photon} {v B : PhotonWord} (hv : IsClosedCovered v)
    (hB : B ∈ hardBlocks S v) : B ≠ [] :=
  ((hardBlocks_spec S hv.2.1).2 B hB).1

/-- A block has both ends of a hard photon or none. -/
theorem count_hardPhoton_of_mem_hardBlocks {S : Finset Photon} {v B : PhotonWord}
    (hv : IsClosedCovered v) (hB : B ∈ hardBlocks S v) {i : Photon} (hi : i ∈ S) :
    B.count (.photon i) = 0 ∨ B.count (.photon i) = 2 := by
  have h₁ : B.count (.photon i) ≠ 1 := fun h => ((hardBlocks_spec S hv.2.1).2 B hB).2.1 ⟨i, hi, h⟩
  have h₂ := (List.sublist_flatten_of_mem hB).count_le (.photon i)
  rw [flatten_hardBlocks] at h₂
  rcases hv.2.1 i with h | h <;> omega

/-- After each point of a block except the last one a hard photon is open. -/
theorem exists_open_of_mem_hardBlocks {S : Finset Photon} {v B : PhotonWord}
    (hv : IsClosedCovered v) (hB : B ∈ hardBlocks S v) {k : ℕ} (hk : 0 < k) (hkB : k < B.length) :
    ∃ i ∈ S, (B.take k).count (.photon i) = 1 :=
  ((hardBlocks_spec S hv.2.1).2 B hB).2.2 k hk hkB

/-- The hard points of a block contain all ends of the hard photons. -/
theorem count_hardCore {S : Finset Photon} {i : Photon} (hi : i ∈ S) (B : PhotonWord) :
    (hardCore S B).count (.photon i) = B.count (.photon i) :=
  List.count_filter (by simp [IsHardPoint, hi])

/-- The hard points of a block with more than one point form a hard word. -/
theorem isHardWord_hardCore {S : Finset Photon} {v B : PhotonWord} (hv : IsClosedCovered v)
    (hB : B ∈ hardBlocks S v) (hbig : B.length ≠ 1) : IsHardWord (hardCore S B) := by
  have hlen : 1 < B.length := by
    have hn := List.length_pos_iff.mpr (ne_nil_of_mem_hardBlocks hv hB)
    omega
  obtain ⟨i, hi, hop⟩ := exists_open_of_mem_hardBlocks hv hB (k := 1) (by omega) hlen
  have hp : Point.photon i ∈ hardCore S B := by
    apply List.mem_filter.mpr
    exact ⟨(List.take_sublist 1 B).subset (List.count_pos_iff.mp (by omega)),
        by simp [IsHardPoint, hi]⟩
  refine ⟨⟨List.ne_nil_of_mem hp, ?_, ?_⟩, ⟨i, by simpa [photonsOf] using hp⟩, ?_⟩
  · intro j
    by_cases hj : j ∈ S
    · simpa only [count_hardCore hj] using count_hardPhoton_of_mem_hardBlocks hv hB hj
    · left
      apply List.count_eq_zero_of_not_mem
      simp [hardCore, IsHardPoint, hj]
  · intro e he
    let k := e + 1
    have hk : k < (hardCore S B).length := by simp [lineCount, k] at he ⊢; omega
    obtain ⟨j, hj, hcount⟩ : ∃ j ∈ S, ((hardCore S B).take k).count (.photon j) = 1 := by
      have subst_prefix : ∀ (l : PhotonWord) (n : ℕ), n < (hardCore S l).length →
          ∃ m < l.length, (hardCore S l).take n = hardCore S (l.take m) ∧ n ≤ m := by
        intro l
        induction l with
        | nil => simp [hardCore]
        | cons x xs ih =>
          intro n hn
          by_cases hx : IsHardPoint S x
          · cases n with
            | zero => exact ⟨0, by simp, by simp [hardCore], le_rfl⟩
            | succ n =>
              have hcore : hardCore S (x :: xs) = x :: hardCore S xs := by simp [hardCore, hx]
              rw [hcore, List.length_cons] at hn
              obtain ⟨m, hm, heq, hnm⟩ := ih n (by omega)
              exact ⟨m + 1, by simp; omega, by simpa [hardCore, hx] using heq, by omega⟩
          · have hcore : hardCore S (x :: xs) = hardCore S xs := by simp [hardCore, hx]
            rw [hcore] at hn
            obtain ⟨m, hm, heq, hnm⟩ := ih n hn
            exact ⟨m + 1, by simp; omega, by simpa [hardCore, hx] using heq, by omega⟩
      obtain ⟨m, hm, heq, hkm⟩ := subst_prefix B k hk
      obtain ⟨j, hj, hc⟩ := exists_open_of_mem_hardBlocks hv hB (k := m)
          (by dsimp [k] at hkm; omega) hm
      exact ⟨j, hj, by rwa [heq, count_hardCore hj]⟩
    exact ⟨j, by simpa [photonsOver, k] using hcount⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := (of_decide_eq_true (List.mem_filter.mp hx).2 : IsHardPoint S x)
    exact ⟨i, hi⟩

/-- The lengths of finitely many lines, continued by zero. -/
def extendLengths {n : ℕ} (s : Fin n → ℝ) (e : ℕ) : ℝ :=
  if h : e < n then s ⟨e, h⟩ else 0

/-- The continued lengths at a line. -/
@[local simp] theorem extendLengths_fin {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    extendLengths s i = s i := by
  simp [extendLengths, i.isLt]

/-- The continued lengths are not negative. -/
theorem extendLengths_nonneg {n : ℕ} {s : Fin n → ℝ} (hs : s ∈ orth (Fin n)) :
    ∀ e, 0 ≤ extendLengths s e := by
  intro e
  unfold extendLengths
  split
  · exact (mem_orth.mp hs _).le
  · exact le_rfl

/-- A block without other points is its hard core. -/
theorem hardCore_eq_self {S : Finset Photon} {B : PhotonWord} (h : loosePoints S B = []) :
    hardCore S B = B := by
  apply List.filter_eq_self.mpr
  intro x hx
  have hn := List.filter_eq_nil_iff.mp h x hx
  simpa using hn

/-- A block with one other point is its hard core with this point inserted in one of the lines. -/
theorem eq_insertPoint_of_loosePoints {S : Finset Photon} {v B : PhotonWord}
    (hv : IsClosedCovered v) (hB : B ∈ hardBlocks S v) (hbig : B.length ≠ 1) {x : Point 4}
    (hx : loosePoints S B = [x]) :
    loosePosition S B < lineCount (hardCore S B) ∧ B = insertPoint x (hardCore S B) (loosePosition S
        B) := by
  obtain ⟨p, q, he, hp, hnx, hq⟩ := List.filter_eq_cons_iff.mp hx
  have hnx' : ¬IsHardPoint S x := of_decide_eq_true hnx
  have hp' : ∀ y ∈ p, IsHardPoint S y := by
    intro y hy
    simpa using hp y hy
  have hq' : ∀ y ∈ q, IsHardPoint S y := by
    intro y hy
    have hn := List.filter_eq_nil_iff.mp hq y hy
    simpa using hn
  have hc : hardCore S B = p ++ q := by
    have hl : hardCore S p = p := List.filter_eq_self.mpr (by simpa using hp')
    have hr : hardCore S q = q := List.filter_eq_self.mpr (by simpa using hq')
    rw [he, hardCore, List.filter_append, List.filter_cons]
    change hardCore S p ++ (if decide (IsHardPoint S x) then x :: hardCore S q else hardCore S q) =
        _
    simp [hnx', hl, hr]
  have hplace : loosePosition S B = p.length - 1 := by
    unfold loosePosition
    rw [he, List.takeWhile_append_of_pos (by simpa using hp')]
    simp [List.takeWhile, hnx']
  have hplen : 0 < p.length := by
    by_contra! hn
    have hnil : p = [] := List.length_eq_zero_iff.mp (by omega)
    have hlen : 1 < B.length := by
      have := List.length_pos_iff.mpr (ne_nil_of_mem_hardBlocks hv hB); omega
    obtain ⟨i, hi, hop⟩ := exists_open_of_mem_hardBlocks hv hB (k := 1) (by omega) hlen
    simp [he, hnil, List.count_cons] at hop
    exact hnx' ⟨i, hi, by simpa [eq_comm] using hop⟩
  have hqlen : 0 < q.length := by
    by_contra! hn
    have hnil : q = [] := List.length_eq_zero_iff.mp (by omega)
    have hlen : p.length < B.length := by simp [he]
    obtain ⟨i, hi, hop⟩ := exists_open_of_mem_hardBlocks hv hB hplen hlen
    have hph : x ≠ .photon i := fun hh => hnx' ⟨i, hi, hh⟩
    have hcount : B.count (.photon i) = 1 := by
      simpa [he, List.take_append_of_le_length, hnil, List.count_cons, hph] using hop
    rcases count_hardPhoton_of_mem_hardBlocks hv hB hi with h | h <;> omega
  refine ⟨by simp [hc, hplace, lineCount]; omega, ?_⟩
  rw [insertPoint, hc, hplace, show p.length - 1 + 1 = p.length by omega, insertIdx_length_append]
  exact he

/-- Without hard photons the integral of the limit is the value of the word. -/
theorem integral_limitIntegrand_empty (v : PhotonWord) (d : ℝ) (t : Times) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) :
    (∫ s in orth (Fin (lineCount v)), limitIntegrand ∅ v d t F pr ki s) =
      slowValue d t F pr ki v := by
  have hh (s : Fin (lineCount v) → ℝ) := limitIntegrand_empty v d t F pr ki (extendLengths s)
  simp only [extendLengths_fin] at hh
  simp_rw [hh, slowValue, wordIntegral, slowIntegrand, extendLengths_fin, integral_const_mul]
  ring

/-- The integral of the sum of the vector parts is the sum of the numbers `a` over the lines. -/
theorem integral_vectorCoeffSum {d : ℝ} {t : Times} {c : PhotonWord} (hL : WardIdentityUpTo N)
    (hd : d ∈ dimBand) (ht : t ∈ orth Photon) (hc : IsHardWord c) (hsmall : lineCount c ≤ N) :
    (∫ s in orth (Fin (lineCount c)), vectorCoeffSum d t c (extendLengths s)) =
        lineTotal (hardNumbers d t).a c := by
  simp only [vectorCoeffSum, extendLengths_fin, integral_const_mul]
  rw [integral_finsetSum _ (fun (e : Fin (lineCount c)) _ => (hL c hc hsmall d hd t ht e.val
      e.isLt).1)]
  simp only [lineTotal, hardNumbers, ← Finset.mul_sum, timeProduct]
  congr 1
  exact Finset.sum_fin_eq_sum_range _

/-- The integral of the sum of the scalar parts is the sum of the numbers `b` over the lines. -/
theorem integral_scalarCoeffSum {d : ℝ} {t : Times} {c : PhotonWord} (hL : WardIdentityUpTo N)
    (hd : d ∈ dimBand) (ht : t ∈ orth Photon) (hc : IsHardWord c) (hsmall : lineCount c ≤ N) :
    (∫ s in orth (Fin (lineCount c)), scalarCoeffSum d t c (extendLengths s)) =
        lineTotal (hardNumbers d t).b c := by
  simp only [scalarCoeffSum, extendLengths_fin, integral_const_mul]
  rw [integral_finsetSum _ (fun (e : Fin (lineCount c)) _ => (hL c hc hsmall d hd t ht e.val
      e.isLt).2.1)]
  simp only [lineTotal, hardNumbers, ← Finset.mul_sum, timeProduct]
  congr 1
  exact Finset.sum_fin_eq_sum_range _

/-- Both sums are integrable over the lengths of the lines. -/
theorem integrableOn_coeffSums {d : ℝ} {t : Times} {c : PhotonWord} (hL : WardIdentityUpTo N)
    (hd : d ∈ dimBand) (ht : t ∈ orth Photon) (hc : IsHardWord c) (hsmall : lineCount c ≤ N) :
    IntegrableOn (fun s => vectorCoeffSum d t c (extendLengths s)) (orth (Fin (lineCount c))) ∧
    IntegrableOn (fun s => scalarCoeffSum d t c (extendLengths s)) (orth (Fin (lineCount c))) := by
  constructor
  · simpa only [IntegrableOn, vectorCoeffSum, extendLengths_fin] using
      (integrable_finsetSum Finset.univ (fun (e : Fin (lineCount c)) _ =>
        (hL c hc hsmall d hd t ht e.val e.isLt).1)).const_mul
        (timeProduct t c)
  · simpa only [IntegrableOn, scalarCoeffSum, extendLengths_fin] using
      (integrable_finsetSum Finset.univ (fun (e : Fin (lineCount c)) _ =>
        (hL c hc hsmall d hd t ht e.val e.isLt).2.1)).const_mul
        (timeProduct t c)

/-- The integral of the coefficient of a block with one other point is a number of the hard word. -/
theorem integral_onePointCoeff {d : ℝ} {t : Times} {c : PhotonWord} {x : Point 4} {e n : ℕ}
    (he : e < lineCount c) (hn : n = lineCount c + 1) :
    (∫ s in orth (Fin n), onePointCoeff d t c x e (extendLengths s)) =
      if x = .unit then (hardNumbers d t).g c e else (hardNumbers d t).v c e := by
  by_cases hx : x = .unit
  · rw [ite_eq_left hx]
    cases hn.trans (lineCount_insertPoint c (.unit : Point 4) he).symm
    simp only [onePointCoeff, hx, ite_true, extendLengths_fin, integral_const_mul, hardNumbers,
        timeProduct]
  · rw [ite_eq_right hx]
    cases hn.trans (lineCount_insertPoint c (.external : Point 4) he).symm
    simp only [onePointCoeff, hx, ite_false, extendLengths_fin, integral_const_mul, hardNumbers,
        timeProduct]

/-- This coefficient is integrable. -/
theorem integrableOn_onePointCoeff {d : ℝ} {t : Times} {c : PhotonWord} {x : Point 4} {e n : ℕ}
    (hL : WardIdentityUpTo N) (hd : d ∈ dimBand) (ht : t ∈ orth Photon) (hc : IsHardWord c)
    (hsmall : lineCount c ≤ N) (he : e < lineCount c) (hn : n = lineCount c + 1) :
    IntegrableOn (fun s => onePointCoeff d t c x e (extendLengths s)) (orth (Fin n)) := by
  by_cases hx : x = .unit
  · cases hn.trans (lineCount_insertPoint c (.unit : Point 4) he).symm
    simpa only [IntegrableOn, onePointCoeff, hx, ite_true, extendLengths_fin] using
      (hL c hc hsmall d hd t ht e he).2.2.2.1.const_mul (timeProduct t c)
  · cases hn.trans (lineCount_insertPoint c (.external : Point 4) he).symm
    simpa only [IntegrableOn, onePointCoeff, hx, ite_false, extendLengths_fin] using
      (hL c hc hsmall d hd t ht e he).2.2.1.const_mul (timeProduct t c)

/-- A renumbering of the lines preserves the measure on the positive lengths. -/
theorem measurePreserving_orth_piCongrLeft {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e)
      ((volume : Measure (ι → ℝ)).restrict (orth ι))
      ((volume : Measure (κ → ℝ)).restrict (orth κ)) := by
  simp only [orth, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ).restrict (Ioi 0)) e

/-- For two groups of lines the measure on the positive lengths is the product measure. -/
theorem measurePreserving_orth_sum {ι κ : Type} [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ))
      ((volume : Measure (ι ⊕ κ → ℝ)).restrict (orth (ι ⊕ κ)))
      (((volume : Measure (ι → ℝ)).restrict (orth ι)).prod
        ((volume : Measure (κ → ℝ)).restrict (orth κ))) := by
  simp only [orth, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ).restrict (Ioi 0))

/-- The integral over the lengths of no lines. -/
@[local simp] theorem integral_orth_fin_zero (a : ℝ) :
    (∫ _ : Fin 0 → ℝ in orth (Fin 0), a) = a := by
  simp [integral_const, measureReal_def, orth, volume_pi, Measure.restrict_pi_pi]

/-- With at most one line the identity is the only pairing. -/
theorem pairings_of_subsingleton (n : ℕ) [Subsingleton (Fin n)] :
    pairings n = {1} := by
  ext σ
  have h : σ = 1 := Equiv.ext fun i => Subsingleton.elim _ _
  subst σ
  simp [pairings]

/-- The integrand at rest of a word that is one unit point. -/
theorem slowIntegrand_unit (d : ℝ) (t : Times) (s : ℕ → ℝ) :
    slowIntegrand ([.unit] : PhotonWord) d t [restFactor] (.idx 0) (.idx 1) s = 4 := by
  have hg : lineCount ([.unit] : PhotonWord) = 0 := rfl
  have : Subsingleton (Fin (lineCount ([.unit] : PhotonWord))) := by rw [hg]; infer_instance
  have hpair := pairings_of_subsingleton (lineCount ([.unit] : PhotonWord))
  simp [slowIntegrand, gaussianWeight, gram, photonTime, exponent, source, gramInv, traceMoment, hg,
      hpair,
    wordFactors, pointFactors, List.ofFn_succ, restFactor, wordTrace, FormalTrace.expand,
    letterTrace]

/-- The integrand at rest of two unit points with a line of length zero between them. -/
theorem slowIntegrand_unit_unit (d : ℝ) (t : Times) :
    slowIntegrand ([.unit, .unit] : PhotonWord) d t [restFactor] (.idx 0) (.idx 1) (fun _ => 0) =
        8 := by
  have hg : lineCount ([.unit, .unit] : PhotonWord) = 1 := rfl
  have : Subsingleton (Fin (lineCount ([.unit, .unit] : PhotonWord))) := by rw [hg]; infer_instance
  have hpair := pairings_of_subsingleton (lineCount ([.unit, .unit] : PhotonWord))
  simp [slowIntegrand, gaussianWeight, gram, photonTime, exponent, source, gramInv, traceMoment, hg,
      hpair,
    wordFactors, pointFactors, List.ofFn_succ, lineNumerator, lineMean, restFactor, wordTrace,
        FormalTrace.expand,
    letterTrace, pairing,
    joined]
  norm_num

/-- The integrand of a word is measurable in the lengths of all lines. -/
theorem measurable_slowIntegrand (v : PhotonWord) (d : ℝ) (t : Times) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) :
    Measurable (fun s : Fin (lineCount v) → ℝ =>
      slowIntegrand v d t F pr ki (extendLengths s)) := by
  simpa only [slowIntegrand, extendLengths_fin] using
    measurable_gaussianWeight_mul_traceMoment v d t F pr ki

/-- An exponential that decays in the sum of the lengths is integrable. -/
theorem integrableOn_exp_neg_sum {ι : Type} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ι → ℝ => Real.exp (-c * ∑ i, x i)) (orth ι) := by
  simp only [IntegrableOn, orth, volume_pi, Measure.restrict_pi_pi]
  simp_rw [Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (fun _ => integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)

/-- The integrand of a word is integrable if the lengths of its lines are functions of other lengths
and their sum is at least the sum of these. -/
theorem integrableOn_slowIntegrand {ι : Type} [Fintype ι] {v : PhotonWord} {d : ℝ} {t : Times}
    {F : List (Factor ℝ)} {pr ki : Letter ℝ} {s : (ι → ℝ) → ℕ → ℝ}
    (hd : d ∈ dimBand) (ht : t ∈ orth Photon) (hv : IsClosedCovered v)
    (hm : ∀ j < lineCount v, Measurable (fun x => s x j))
    (hn : ∀ x ∈ orth ι, ∀ j, 0 ≤ s x j)
    (hs : ∀ x ∈ orth ι, (∑ i, x i) ≤ ∑ j ∈ Finset.range (lineCount v), s x j) :
    IntegrableOn (fun x => slowIntegrand v d t F pr ki (s x)) (orth ι) := by
  obtain ⟨C, c, hc, hbound⟩ := abs_slowIntegrand_le_exp v hv d hd t ht F pr ki
  have hC : 0 ≤ C := by
    have hz := (abs_nonneg _).trans (hbound (fun _ => 0) (fun _ => le_rfl))
    simpa using hz
  have hcomp : Measurable (fun x : ι → ℝ => fun j : Fin (lineCount v) => s x j) :=
    Measurable.of_eval (fun (j : Fin (lineCount v)) => hm j.val j.isLt)
  have hmeas : Measurable (fun x => slowIntegrand v d t F pr ki (s x)) := by
    simpa only [Function.comp_def, slowIntegrand, extendLengths_fin] using
      (measurable_slowIntegrand v d t F pr ki).comp hcomp
  apply ((integrableOn_exp_neg_sum (ι := ι) hc).const_mul C).mono' hmeas.aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_orth).mpr
  exact Eventually.of_forall fun x hx => by
    rw [Real.norm_eq_abs]
    exact (hbound _ (hn x hx)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hs x hx)
          (by linarith))) hC)

/-- The integral over the lengths of no lines is the value at the only point. -/
theorem integral_orth_of_no_lines (n : ℕ) (h : n = 0) (f : (Fin n → ℝ) → ℝ) :
    (∫ s in orth (Fin n), f s) = f (fun _ => 0) := by
  subst n
  have hf (s : Fin 0 → ℝ) : f s = f (fun _ => 0) := congrArg f (funext fun i => i.elim0)
  simp_rw [hf]
  exact integral_orth_fin_zero _

/-- If the word is one block, the limit is the sum of the terms of this block. -/
theorem limitIntegrand_of_one_block {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v)
    (hb : hardBlocks S v = [v]) {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon)
    {F : List (Factor ℝ)} {pr ki : Letter ℝ} (hF : HasClosedIndices F pr ki v)
    {s : Fin (lineCount v) → ℝ} (hs : s ∈ orth (Fin (lineCount v))) :
    limitIntegrand S v d t F pr ki s = ((blockTerms d t S v 0).map fun x =>
      x.coeff (extendLengths s) * limitIntegrand ∅ x.word d t F pr ki (fun e =>
          x.lengths (extendLengths s) e)).sum := by
  have h := limitIntegrand_eq_sum S v hv d hd t ht F pr ki hF (extendLengths s)
      (extendLengths_nonneg hs)
  simpa only [extendLengths_fin, hb, limitTerms, List.map_cons, List.map_nil,
      List.flatMap_singleton',
    List.map_map, Function.comp_def, mul_one, List.append_nil, ite_true] using h

/-- The limits at rest for the two words that can be left of a word that is one block. -/
theorem limitIntegrand_units (d : ℝ) (t : Times) :
    (limitIntegrand ∅ ([.unit] : PhotonWord) d t [restFactor] (.idx 0) (.idx 1) (fun _ => 0) = 4) ∧
    (limitIntegrand ∅ ([.unit, .unit] : PhotonWord) d t [restFactor] (.idx 0) (.idx 1) (fun _ => 0)
        = -8) := by
  constructor
  · simpa [photonsOf, lineCount, slowIntegrand_unit] using limitIntegrand_empty
      ([.unit] : PhotonWord) d t [restFactor] (.idx 0) (.idx 1) (fun _ => 0)
  · simpa [photonsOf, lineCount, slowIntegrand_unit_unit] using limitIntegrand_empty
      ([.unit, .unit] : PhotonWord) d t [restFactor]
      (.idx 0) (.idx 1) (fun _ => 0)

/-- In the words that are left of one block all lengths are zero. -/
theorem lengths_of_new_lines (f : (ℕ → ℝ) → ℝ) (w : PhotonWord) (s : ℕ → ℝ) (e : ℕ) :
    (LimitTerm.mk f w []).lengths s e = 0 ∧ (LimitTerm.mk f w [none]).lengths s e = 0 := by
  constructor
  · simp [LimitTerm.lengths]
  · cases e <;> simp [LimitTerm.lengths]

/-- A self-energy that is one hard block gives the sum of the numbers `a` and `b` over its lines. -/
theorem integral_limitIntegrand_of_closed_word (hL : WardIdentityUpTo N) {d : ℝ} (hd : d ∈ dimBand)
    {t : Times} (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v)
    (hcore : HasShortCores N S v) (hb : hardBlocks S v = [v]) (hlen : v.length ≠ 1)
    (hloose : loosePoints S v = []) (hpv : v.count .external = 0)
    (hF : HasClosedIndices [restFactor] (.idx 0) (.idx 1) v) :
    (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t [restFactor] (.idx 0) (.idx 1) s) / 4 =
      lineTotal (hardNumbers d t).a (hardCore S v) +
        lineTotal (hardNumbers d t).b (hardCore S v) := by
  have hmem : v ∈ hardBlocks S v := by simp [hb]
  have hc := isHardWord_hardCore hv hmem hlen
  have hsmall := hcore v hmem hpv
  rw [hardCore_eq_self hloose] at hc hsmall ⊢
  obtain ⟨h₁, h₂⟩ := limitIntegrand_units d t
  have heq : EqOn (fun s => limitIntegrand S v d t [restFactor] (.idx 0) (.idx 1) s)
      (fun s => 4 * (vectorCoeffSum d t v (extendLengths s) + scalarCoeffSum d t v (extendLengths
          s))) (orth (Fin (lineCount v))) := by
    intro s hs
    dsimp only
    rw [limitIntegrand_of_one_block hv hb hd ht hF hs]
    simp only [blockTerms, hlen, ite_false, hloose, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, zero_add, (lengths_of_new_lines _ _ _ _).1, (lengths_of_new_lines _ _ _ _).2,
          h₁, h₂]
    ring
  obtain ⟨ha, hbb⟩ := integrableOn_coeffSums hL hd ht hc hsmall
  rw [setIntegral_congr_fun measurableSet_orth heq, integral_const_mul,
    integral_add ha hbb, integral_vectorCoeffSum hL hd ht hc hsmall, integral_scalarCoeffSum hL hd
        ht hc hsmall]
  ring

/-- A word that is one block with one other point gives the number of the hard word times the value
of this point. -/
theorem integral_limitIntegrand_of_one_loose {d : ℝ} (hd : d ∈ dimBand) {t : Times}
    (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord} {x : Point 4}
    (hv : IsClosedCovered v) (hb : hardBlocks S v = [v]) (hlen : v.length ≠ 1)
    (hx : loosePoints S v = [x]) {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : HasClosedIndices F pr ki v) :
    (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t F pr ki s) =
      (if x = .unit then (hardNumbers d t).g (hardCore S v) (loosePosition S v) else
        (hardNumbers d t).v (hardCore S v) (loosePosition S v)) * slowValue d t F pr ki [x] := by
  obtain ⟨he, hword⟩ := eq_insertPoint_of_loosePoints hv (by simp [hb]) hlen hx
  have hn : lineCount v = lineCount (hardCore S v) + 1 := (congrArg lineCount hword).trans
      (lineCount_insertPoint _ _ he)
  have hconst : limitIntegrand ∅ ([x] : PhotonWord) d t F pr ki (fun _ => 0) = slowValue d t F pr ki
      [x] := by
    rw [← integral_limitIntegrand_empty]
    exact (integral_orth_of_no_lines _ rfl _).symm
  have heq : EqOn (fun s => limitIntegrand S v d t F pr ki s)
      (fun s => onePointCoeff d t (hardCore S v) x (loosePosition S v) (extendLengths s) *
          slowValue d t F pr ki [x])
      (orth (Fin (lineCount v))) := by
    intro s hs
    dsimp only
    rw [limitIntegrand_of_one_block hv hb hd ht hF hs]
    simp [blockTerms, hlen, hx, (lengths_of_new_lines _ _ _ _).1, hconst]
  rw [setIntegral_congr_fun measurableSet_orth heq, integral_mul_const, integral_onePointCoeff he
      hn]

/-- If a block has two points that belong to no hard photon, there are no terms. -/
theorem limitTerms_and_replaceBlocks_eq_nil (d : ℝ) (t : Times) (D : HardNumbers)
    (S : Finset Photon) (p : ℕ) {bs : List PhotonWord} {B : PhotonWord} (hb : B ∈ bs)
    (hB : B.length ≠ 1) (hL : 2 ≤ (loosePoints S B).length) :
    limitTerms d t S p bs = [] ∧ replaceBlocks D S bs = [] := by
  induction bs generalizing p with
  | nil => simp at hb
  | cons a as ih =>
    rw [List.mem_cons] at hb
    rcases hb with rfl | hb
    · have h : ∃ x y ys, loosePoints S B = x :: y :: ys := by
        cases he : loosePoints S B with
        | nil => simp [he] at hL
        | cons x xs =>
          cases xs with
          | nil => simp [he] at hL
          | cons y ys => exact ⟨x, y, ys, rfl⟩
      obtain ⟨x, y, ys, h⟩ := h
      simp [limitTerms, replaceBlocks, blockTerms, replaceHardBlock, hB, h]
    · rcases ih (p + a.length) hb with ⟨hg, he⟩
      simp [limitTerms, replaceBlocks, hg, he]

/-- The number of the first point of a block. -/
def blockStart (bs : List PhotonWord) (i : ℕ) : ℕ := (bs.take i).flatten.length

/-- The next block starts after the points of the current one. -/
theorem blockStart_succ (bs : List PhotonWord) (i : Fin bs.length) :
    blockStart bs (i.val + 1) = blockStart bs i + bs[i.val].length := by
  simp only [blockStart, List.take_succ_eq_append_getElem i.isLt, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]

/-- The numbers of the first points increase. -/
theorem blockStart_mono (bs : List PhotonWord) : Monotone (blockStart bs) := by
  intro i j hij
  unfold blockStart
  have h := ((List.take_sublist i (bs.take j)).flatten).length_le
  simpa [List.take_take, Nat.min_eq_left hij] using h

/-- The number of the first point of a block is at most the length of the word. -/
theorem blockStart_le (bs : List PhotonWord) (i : ℕ) : blockStart bs i ≤ bs.flatten.length :=
  ((List.take_sublist i bs).flatten).length_le

/-- The number of points of a word is the sum over its blocks. -/
theorem length_flatten_eq_sum (bs : List PhotonWord) :
    bs.flatten.length = ∑ i : Fin bs.length, bs[i.val].length := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [Fin.sum_univ_succ, ih]

/-- The lines of a word are the lines inside its blocks and one line between any two neighbours. -/
theorem lineCount_flatten (bs : List PhotonWord) (h : ∀ b ∈ bs, b ≠ []) :
    lineCount bs.flatten = (∑ i : Fin bs.length, lineCount (bs[i.val])) + (bs.length - 1) := by
  have hh : bs.flatten.length = (∑ i : Fin bs.length, lineCount bs[i.val]) + bs.length := by
    calc
      _ = ∑ i : Fin bs.length, (lineCount bs[i.val] + 1) := by
        rw [length_flatten_eq_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hp := List.length_pos_iff.mpr (h bs[i.val] (List.getElem_mem _))
        unfold lineCount
        omega
      _ = _ := by simp [Finset.sum_add_distrib]
  cases bs with
  | nil => simp [lineCount]
  | cons b bs =>
    change (b :: bs).flatten.length - 1 = _
    simp only [List.length_cons] at hh ⊢
    omega

/-- The lines inside the blocks. -/
abbrev BlockLines (bs : List PhotonWord) := (i : Fin bs.length) × Fin (lineCount (bs[i.val]))
/-- The lines between two blocks. -/
abbrev BoundaryLines (bs : List PhotonWord) := Fin (bs.length - 1)
/-- The lines inside the blocks and the lines between them. -/
abbrev AllLines (bs : List PhotonWord) := BlockLines bs ⊕ BoundaryLines bs

/-- The block of a line. A line between two blocks belongs to the first one. -/
def blockOfLine {bs : List PhotonWord} : AllLines bs → Fin bs.length
  | .inl x => x.1
  | .inr i => ⟨i.val, by have := i.isLt; omega⟩

/-- The number of a line in its block. The line after the block has the last number. -/
def numberInBlock {bs : List PhotonWord} : AllLines bs → ℕ
  | .inl x => x.2.val
  | .inr i => lineCount (bs[i.val]'(by have := i.isLt; omega))

/-- The number of a line in its block is less than the number of points of the block. -/
theorem numberInBlock_lt {bs : List PhotonWord} (hb : ∀ b ∈ bs, b ≠ []) (x : AllLines bs) :
    numberInBlock x < bs[(blockOfLine x).val].length := by
  have hh := List.length_pos_iff.mpr (hb bs[(blockOfLine x).val] (List.getElem_mem _))
  cases x with
  | inl x =>
    obtain ⟨i, e⟩ := x
    have he := e.isLt
    simp only [numberInBlock, blockOfLine] at hh ⊢
    unfold lineCount at he
    omega
  | inr i => simpa [numberInBlock, blockOfLine, lineCount] using (Nat.sub_lt hh (by decide : 0 < 1))

/-- The number of a line in the word. -/
def lineOfBlocks {bs : List PhotonWord} (hb : ∀ b ∈ bs, b ≠ []) (x : AllLines bs) :
    Fin (lineCount bs.flatten) :=
  ⟨blockStart bs (blockOfLine x) + numberInBlock x, by
    cases x with
    | inl x =>
      obtain ⟨i, e⟩ := x
      have he := e.isLt
      have hh := blockStart_le bs (i.val + 1)
      rw [blockStart_succ bs i] at hh
      simp only [blockOfLine, numberInBlock, lineCount] at he ⊢
      omega
    | inr i =>
      let j : Fin bs.length := blockOfLine (.inr i)
      have hj : j.val + 1 < bs.length := by have := i.isLt; dsimp [j, blockOfLine]; omega
      let k : Fin bs.length := ⟨j.val + 1, hj⟩
      have hl := blockStart_le bs (k.val + 1)
      rw [blockStart_succ bs k] at hl
      have hk := List.length_pos_iff.mpr (hb bs[k.val] (List.getElem_mem _))
      have hnext := blockStart_succ bs j
      change blockStart bs j + lineCount bs[j.val] < lineCount bs.flatten
      change blockStart bs (j.val + 1) + bs[k.val].length ≤ bs.flatten.length at hl
      rw [hnext] at hl
      have hjpos := List.length_pos_iff.mpr (hb bs[j.val] (List.getElem_mem _))
      unfold lineCount
      omega⟩

/-- Different lines of the blocks have different numbers in the word. -/
theorem lineOfBlocks_injective {bs : List PhotonWord} (hb : ∀ b ∈ bs, b ≠ []) :
    Function.Injective (lineOfBlocks hb) := by
  intro x y h
  have he := congrArg Fin.val h
  change blockStart bs (blockOfLine x) + numberInBlock x = blockStart bs (blockOfLine y) +
      numberInBlock y at he
  have hlt (u v : AllLines bs) (huv : (blockOfLine u).val < (blockOfLine v).val) :
      blockStart bs (blockOfLine u) + numberInBlock u < blockStart bs (blockOfLine v) +
          numberInBlock v := by
    have hu := numberInBlock_lt hb u
    have hc := blockStart_mono bs (show (blockOfLine u).val + 1 ≤ (blockOfLine v).val by omega)
    rw [blockStart_succ bs (blockOfLine u)] at hc
    omega
  have hi : (blockOfLine x).val = (blockOfLine y).val := by
    rcases lt_trichotomy (blockOfLine x).val (blockOfLine y).val with hxy | hxy | hyx
    · exact (ne_of_lt (hlt x y hxy) he).elim
    · exact hxy
    · exact (ne_of_lt (hlt y x hyx) he.symm).elim
  have ho : numberInBlock x = numberInBlock y := by rw [hi] at he; omega
  rcases x with ⟨i, e⟩ | i <;> rcases y with ⟨j, f⟩ | j
  · have hh : i = j := Fin.ext hi
    subst j
    exact congrArg Sum.inl (congrArg (Sigma.mk i) (Fin.ext ho : e = f))
  · have h₁ := e.isLt
    simp only [blockOfLine, numberInBlock] at hi ho
    simp only [hi] at h₁
    omega
  · have h₁ := f.isLt
    simp only [blockOfLine, numberInBlock] at hi ho
    simp only [← hi] at h₁
    omega
  · exact congrArg Sum.inr (Fin.ext hi : i = j)

/-- The lines inside and between the blocks are the lines of the word. -/
def lineOfBlocksEquiv {bs : List PhotonWord} (hb : ∀ b ∈ bs, b ≠ []) :
    AllLines bs ≃ Fin (lineCount bs.flatten) :=
  Equiv.ofBijective (lineOfBlocks hb) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨lineOfBlocks_injective hb, by simp [lineCount_flatten bs hb]⟩)

/-- All choices of one entry from each of finitely many lists. -/
def selections {α : Type} : (n : ℕ) → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n + 1, L => (L 0).flatMap fun x => (selections n (fun i => L i.succ)).map (Fin.cons x)

/-- A chosen entry belongs to its list. -/
theorem mem_of_mem_selections {α : Type} {n : ℕ} {L : Fin n → List α} {x : Fin n → α}
    (hx : x ∈ selections n L) (i : Fin n) : x i ∈ L i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, hh⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hh
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using ih hy j

/-- The choices for the terms of a block: two for a block without other points, one for the other
blocks that have a term. -/
def blockChoices (S : Finset Photon) (B : PhotonWord) : List Bool :=
  if B.length = 1 then [false] else
  match loosePoints S B with
  | [] => [false, true]
  | [_] => [false]
  | _ => []

/-- The term of a block for a choice. -/
def chosenBlock (d : ℝ) (t : Times) (S : Finset Photon) (B : PhotonWord) (p : ℕ) (a : Bool) :
    LimitTerm :=
  if B.length = 1 then ⟨fun _ => 1, B, []⟩ else
  match loosePoints S B with
  | [] => if a then ⟨fun s => -vectorCoeffSum d t B (fun e => s (p + e)), [.unit, .unit], [none]⟩
      else ⟨fun s => scalarCoeffSum d t B (fun e => s (p + e)) - vectorCoeffSum d t B (fun e =>
          s (p + e)), [.unit], []⟩
  | [x] =>
      ⟨fun s => onePointCoeff d t (hardCore S B) x (loosePosition S B) (fun e => s (p + e)), [x],
          []⟩
  | _ => ⟨fun _ => 0, [], []⟩

/-- The terms of a block are the terms for its choices. -/
theorem blockTerms_eq_map_choices (d : ℝ) (t : Times) (S : Finset Photon) (B : PhotonWord) (p : ℕ) :
    blockTerms d t S B p = (blockChoices S B).map (chosenBlock d t S B p) := by
  by_cases h : B.length = 1
  · simp [blockTerms, blockChoices, chosenBlock, h]
  · cases hl : loosePoints S B with
    | nil => simp [blockTerms, blockChoices, chosenBlock, h, hl]
    | cons x xs => cases xs <;> simp [blockTerms, blockChoices, chosenBlock, h, hl]

/-- The term of the limit for a choice at each block. -/
def chosenTerm (d : ℝ) (t : Times) (S : Finset Photon) :
    (p : ℕ) → (bs : List PhotonWord) → (Fin bs.length → Bool) → LimitTerm
  | _, [], _ => ⟨fun _ => 1, [], []⟩
  | p, B :: Bs, a =>
    let x := chosenBlock d t S B p (a 0)
    let y := chosenTerm d t S (p + B.length) Bs (fun i => a i.succ)
    ⟨fun s => x.coeff s * y.coeff s, x.word ++ y.word,
      x.lineSource ++ (if Bs = [] then [] else [some (p + B.length - 1)]) ++ y.lineSource⟩

/-- The terms of the limit are the terms for all choices. -/
theorem limitTerms_eq_map_choices (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ)
    (bs : List PhotonWord) :
    limitTerms d t S p bs = ((selections bs.length (fun i => blockChoices S bs[i.val])).map
      (chosenTerm d t S p bs)) := by
  induction bs generalizing p with
  | nil => rfl
  | cons B Bs ih =>
    rw [limitTerms, blockTerms_eq_map_choices, ih]
    simp only [List.length_cons, selections, Fin.val_zero, List.getElem_cons_zero,
        List.getElem_cons_succ,
      Fin.val_succ, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
      chosenTerm, Fin.cons_zero, Fin.cons_succ]

/-- The coefficient and the word of `replaceHardBlock` for a choice. -/
def chosenReplacement (D : HardNumbers) (S : Finset Photon) (B : PhotonWord) (a : Bool) :
    ℝ × PhotonWord :=
  if B.length = 1 then (1, B) else
  match loosePoints S B with
  | [] =>
      if a then (lineTotal D.a (hardCore S B) + lineTotal D.b (hardCore S B), [.unit]) else
          (lineTotal D.a (hardCore S B), [])
  | [.unit] => (D.g (hardCore S B) (loosePosition S B), [.unit])
  | [.external] => (D.v (hardCore S B) (loosePosition S B), [.external])
  | [x] => (-D.a (hardCore S B) (loosePosition S B), [x])
  | _ => (0, [])

/-- The entries of `replaceHardBlock` belong to the same choices. -/
theorem replaceHardBlock_eq_map_choices (D : HardNumbers) (S : Finset Photon) (B : PhotonWord) :
    replaceHardBlock D S B = (blockChoices S B).map (chosenReplacement D S B) := by
  by_cases h : B.length = 1
  · simp [replaceHardBlock, chosenReplacement, blockChoices, h]
  · cases hl : loosePoints S B with
    | nil => simp [replaceHardBlock, chosenReplacement, blockChoices, h, hl]
    | cons x xs =>
        cases x <;> cases xs <;> simp [replaceHardBlock, chosenReplacement, blockChoices, h, hl]

/-- The coefficient of a term is the product of the coefficients of the blocks. -/
theorem coeff_chosenTerm (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ) (bs : List PhotonWord)
    (a : Fin bs.length → Bool) (s : ℕ → ℝ) :
    (chosenTerm d t S p bs a).coeff s = ∏ i : Fin bs.length,
      (chosenBlock d t S bs[i.val] (p + blockStart bs i) (a i)).coeff s := by
  induction bs generalizing p with
  | nil => simp [chosenTerm]
  | cons B Bs ih =>
    simp only [List.length_cons, chosenTerm, Fin.prod_univ_succ, blockStart, Fin.val_zero,
      List.take_zero, List.flatten_nil, List.length_nil,
      Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_succ,
          List.take_succ_cons,
      List.flatten_cons, List.length_append, ← Nat.add_assoc]
    rw [ih]
    rfl

/-- The word of a term consists of the parts that are left of the blocks. -/
theorem word_chosenTerm (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ) (bs : List PhotonWord)
    (a : Fin bs.length → Bool) :
    (chosenTerm d t S p bs a).word =
      (List.ofFn fun i : Fin bs.length => (chosenBlock d t S bs[i.val] 0 (a i)).word).flatten := by
  induction bs generalizing p with
  | nil => rfl
  | cons B Bs ih =>
    rw [chosenTerm, List.ofFn_succ]
    simp only [List.flatten_cons, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ]
    rw [ih]
    congr 1
    by_cases h : B.length = 1
    · simp [chosenBlock, h]
    · cases hl : loosePoints S B with
      | nil => cases a 0 <;> simp [chosenBlock, h, hl]
      | cons x xs => cases xs <;> simp [chosenBlock, h, hl]

/-- For finitely many groups of lines the measure on the positive lengths is the product measure. -/
theorem measurePreserving_orth_piCurry {ι : Type} {κ : ι → Type} [Fintype ι] [∀ i, Fintype (κ i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ))
      ((volume : Measure ((Sigma κ) → ℝ)).restrict (orth (Sigma κ)))
      (Measure.pi fun i => (volume : Measure (κ i → ℝ)).restrict (orth (κ i))) := by
  let E := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)
  apply MeasurePreserving.symm E.symm
  simp only [orth, volume_pi, Measure.restrict_pi_pi]
  refine ⟨E.symm.measurable, (Measure.pi_eq (fun s _ => ?_)).symm⟩
  have he : E.symm ⁻¹' (univ.pi s) = univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, E, MeasurableEquiv.coe_piCurry_symm,
        Sigma.uncurry]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h ij => h ij.1 ij.2⟩
  rw [E.symm.map_apply, he]
  simp only [Measure.pi_pi, Fintype.prod_sigma]

/-- The integral of a finite sum of integrable functions. -/
theorem integral_list_sum {X A : Type} [MeasurableSpace X] (μ : Measure X)
    (xs : List A) (f : A → X → ℝ) (h : ∀ a ∈ xs, Integrable (f a) μ) :
    Integrable (fun z => (xs.map fun a => f a z).sum) μ ∧
      (∫ z, (xs.map fun a => f a z).sum ∂μ) = (xs.map fun a => ∫ z, f a z ∂μ).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hi, he⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have ha := h a List.mem_cons_self
    exact ⟨ha.add hi, by simp only [List.map_cons, List.sum_cons, integral_add ha hi, he]⟩

/-- The integral of a finite sum of products with a common factor of the first variable. -/
theorem integral_prod_list_sum {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (xs : List A) (f : X → ℝ) (g : A → Y → ℝ) (h : ∀ a ∈ xs, Integrable (g a) ν) :
    (∫ z, (xs.map fun a => f z.1 * g a z.2).sum ∂μ.prod ν) =
      (xs.map fun a => (∫ x, f x ∂μ) * ∫ y, g a y ∂ν).sum := by
  have hdist (c : ℝ) (v : A → ℝ) (l : List A) : (l.map (fun a => c * v a)).sum = c *
      (l.map v).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, mul_add]
  simp_rw [hdist]
  rw [integral_prod_mul f (fun y => (xs.map fun a => g a y).sum), (integral_list_sum ν xs g h).2]

/-- **The integral of a sum of products**: each summand is a product of functions of separate
variables. A factor that is the same in all summands need not be integrable. -/
theorem integral_prod_mul_list_sum {ι A Y : Type} [Fintype ι] [MeasurableSpace Y] {X : ι → Type}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (ν : Measure Y) [SigmaFinite ν] (xs : List A) (p : ι → Prop)
    (f : A → ∀ i, X i → ℝ) (g : A → Y → ℝ) (common : ∀ i, X i → ℝ)
    (hc : ∀ a ∈ xs, ∀ i, p i → f a i = common i)
    (hi : ∀ a ∈ xs, ∀ i, ¬p i → Integrable (f a i) (μ i))
    (hg : ∀ a ∈ xs, Integrable (g a) ν) :
    (∫ z, (xs.map fun a => (∏ i, f a i (z.1 i)) * g a z.2).sum ∂(Measure.pi μ).prod ν) =
      (xs.map fun a => (∏ i, ∫ x, f a i x ∂μ i) * ∫ y, g a y ∂ν).sum := by
  let μ₁ := Measure.pi (fun i : Subtype p => μ i)
  let μ₂ := Measure.pi (fun i : Subtype (fun i => ¬p i) => μ i)
  let E := ((MeasurableEquiv.piEquivPiSubtypeProd X p).prodCongr (MeasurableEquiv.refl Y)).trans
    MeasurableEquiv.prodAssoc
  have hE : MeasurePreserving E ((Measure.pi μ).prod ν) (μ₁.prod (μ₂.prod ν)) :=
    (measurePreserving_prodAssoc μ₁ μ₂ ν).comp
      ((measurePreserving_piEquivPiSubtypeProd μ p).prod (MeasurePreserving.id ν))
  let F := fun z : (i : Subtype p) → X i => ∏ i : Subtype p, common i (z i)
  let G := fun a (z : ((i : Subtype (fun i => ¬p i)) → X i) × Y) =>
    (∏ i : Subtype (fun i => ¬p i), f a i (z.1 i)) * g a z.2
  have hG : ∀ a ∈ xs, Integrable (G a) (μ₂.prod ν) := by
    intro a ha
    exact (Integrable.fintype_prod_dep (fun (i : Subtype (fun i => ¬p i)) =>
      hi a ha i i.2)).mul_prod (hg a ha)
  calc
    _ = ∫ z, (xs.map fun a => F z.1 * G a z.2).sum ∂μ₁.prod (μ₂.prod ν) := by
      rw [← hE.integral_comp']
      apply congrArg (integral ((Measure.pi μ).prod ν))
      funext z
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      change (∏ i, f a i (z.1 i)) * g a z.2 =
        (∏ i : Subtype p, common i (z.1 i)) *
          ((∏ i : Subtype (fun i => ¬p i), f a i (z.1 i)) * g a z.2)
      have hh : (∏ i : Subtype p, f a i (z.1 i)) = ∏ i : Subtype p, common i (z.1 i) :=
        Finset.prod_congr rfl (fun i _ => congrFun (hc a ha i i.2) (z.1 i))
      rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => f a i (z.1 i)), hh, mul_assoc]
    _ = _ := by
      rw [integral_prod_list_sum μ₁ (μ₂.prod ν) xs F G hG]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      have hF : (∫ x, F x ∂μ₁) = ∏ i : Subtype p, ∫ x, f a i x ∂μ i := by
        rw [show F = fun x => ∏ i : Subtype p, common i (x i) from rfl,
            integral_fintype_prod_eq_prod]
        exact Finset.prod_congr rfl (fun i _ => by rw [hc a ha i i.2])
      have hG' : (∫ z, G a z ∂μ₂.prod ν) =
          (∏ i : Subtype (fun i => ¬p i), ∫ x, f a i x ∂μ i) * ∫ y, g a y ∂ν := by
        exact (integral_prod_mul (fun (x : (i : Subtype (fun i => ¬p i)) → X i) =>
          ∏ i : Subtype (fun i => ¬p i), f a i (x i)) (g a)).trans
          (congrArg (· * ∫ y, g a y ∂ν) (integral_fintype_prod_eq_prod _))
      rw [hF, hG', ← mul_assoc,
        Fintype.prod_subtype_mul_prod_subtype p (fun i => ∫ x, f a i x ∂μ i)]

/-- One or more blocks have at least one point. -/
theorem flatten_ne_nil_of_blocks {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v)
    {bs : List PhotonWord} (hbs : ∀ B ∈ bs, B ∈ hardBlocks S v) (hn : bs ≠ []) :
    bs.flatten ≠ [] := by
  obtain ⟨B, hB⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr hn)
  exact List.flatten_ne_nil_iff.mpr ⟨B, hB, ne_nil_of_mem_hardBlocks hv (hbs B hB)⟩

/-- A photon that is not hard is over the line between two blocks. -/
theorem exists_soft_over_boundary {v : PhotonWord} {S : Finset Photon} {p q : List PhotonWord}
    (hv : IsClosedCovered v) (hb : hardBlocks S v = p ++ q) (hp : p ≠ []) (hq : q ≠ []) :
    ∃ i ∉ S, p.flatten.count (.photon i) = 1 := by
  have hpf : 0 < p.flatten.length := List.length_pos_iff.mpr
    (flatten_ne_nil_of_blocks hv (fun B hB => by rw [hb]; exact List.mem_append_left _ hB) hp)
  have hqf : 0 < q.flatten.length := List.length_pos_iff.mpr
    (flatten_ne_nil_of_blocks hv (fun B hB => by rw [hb]; exact List.mem_append_right _ hB) hq)
  have hv' : v = p.flatten ++ q.flatten := by
    have hh := flatten_hardBlocks S v
    rw [hb, List.flatten_append] at hh
    exact hh.symm
  have hcut (i : Photon) (hi : i ∈ S) (l : List PhotonWord) (hl : ∀ B ∈ l, B ∈ hardBlocks S v) :
      l.flatten.count (.photon i) % 2 = 0 := by
    induction l with
    | nil => simp
    | cons B l ih =>
      have h₁ := count_hardPhoton_of_mem_hardBlocks hv (hl B (by simp)) hi
      have h₂ := ih fun A hA => hl A (by simp [hA])
      rw [List.flatten_cons, List.count_append]
      omega
  let e := p.flatten.length - 1
  have he : e < lineCount v := by simp only [hv', lineCount, List.length_append, e]; omega
  obtain ⟨i, hi⟩ := hv.2.2 e he
  have he' : e + 1 = p.flatten.length := by omega
  have hc : p.flatten.count (.photon i) = 1 := by
    simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rwa [he', hv', List.take_append_of_le_length le_rfl, List.take_length] at hi
  refine ⟨i, fun hiS => ?_, hc⟩
  have h := hcut i hiS p fun B hB => by rw [hb]; exact List.mem_append_left _ hB
  omega

/-- If a word has several blocks, a block without other points is neither the first nor the last
one. -/
theorem ne_nil_of_closed_block {v B : PhotonWord} {S : Finset Photon} {p q : List PhotonWord}
    (hv : IsClosedCovered v) (h : hardBlocks S v = p ++ B :: q) (hm : (hardBlocks S v).length ≠ 1)
    (hl : loosePoints S B = []) : p ≠ [] ∧ q ≠ [] := by
  constructor
  · intro hp
    subst p
    have hq : q ≠ [] := by intro hq; subst q; simp [h] at hm
    obtain ⟨i, hi, hc⟩ := exists_soft_over_boundary hv (p := [B]) (q := q) h (by simp) hq
    have hn := (count_loosePoints S B i).trans (ite_eq_right hi)
    simp [hl] at hn
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hc
    omega
  · intro hq
    subst q
    have hp : p ≠ [] := by intro hp; subst p; simp [h] at hm
    obtain ⟨i, hi, hc⟩ := exists_soft_over_boundary hv h hp (by simp)
    have hn := (count_loosePoints S B i).trans (ite_eq_right hi)
    simp [hl] at hn
    have hv' : v = p.flatten ++ B := by simpa [h] using (flatten_hardBlocks S v).symm
    have hw := hv.2.1 i
    simp [hv', hc, hn] at hw
    omega

/-- What can be left of a block: its only other point, or no point, one or two unit points if it has
no other point. -/
def IsSlowPart (S : Finset Photon) (B C : PhotonWord) : Prop :=
  (∃ x, loosePoints S B = [x] ∧ C = [x]) ∨
    (loosePoints S B = [] ∧ (C = [] ∨ C = [.unit] ∨ C = [.unit, .unit]))

/-- The point of a block with one point belongs to no hard photon. -/
theorem loosePoints_of_length_one {v B : PhotonWord} {S : Finset Photon} (hv : IsClosedCovered v)
    (hB : B ∈ hardBlocks S v) (hlen : B.length = 1) : loosePoints S B = B := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hn : ¬IsHardPoint S x := by
    rintro ⟨i, hi, rfl⟩
    have hh := count_hardPhoton_of_mem_hardBlocks hv hB hi
    simp at hh
  simp [loosePoints, hn]

/-- The word of a term of a block is a part of this kind, and it is not empty. -/
theorem isSlowPart_chosenBlock {v B : PhotonWord} {S : Finset Photon} (hv : IsClosedCovered v)
    (hB : B ∈ hardBlocks S v) (d : ℝ) (t : Times) (p : ℕ) {a : Bool} (ha : a ∈ blockChoices S B) :
    IsSlowPart S B (chosenBlock d t S B p a).word ∧ (chosenBlock d t S B p a).word ≠ [] := by
  by_cases hlen : B.length = 1
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨Or.inl ⟨x, (loosePoints_of_length_one hv hB hlen).trans hx, by simp [chosenBlock, hx]⟩,
      by simp [chosenBlock, hx]⟩
  · cases hl : loosePoints S B with
    | nil => cases a <;> simp [IsSlowPart, chosenBlock, hlen, hl]
    | cons x xs =>
      cases xs with
      | nil => simp [IsSlowPart, chosenBlock, hlen, hl]
      | cons y ys => simp [blockChoices, hlen, hl] at ha

/-- The word of an entry of `replaceHardBlock` is a part of this kind. -/
theorem isSlowPart_chosenReplacement {v B : PhotonWord} {S : Finset Photon} (hv : IsClosedCovered v)
    (hB : B ∈ hardBlocks S v) (D : HardNumbers) {a : Bool} (ha : a ∈ blockChoices S B) :
    IsSlowPart S B (chosenReplacement D S B a).2 := by
  by_cases hlen : B.length = 1
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    exact Or.inl ⟨x, (loosePoints_of_length_one hv hB hlen).trans hx,
        by simp [chosenReplacement, hx]⟩
  · cases hl : loosePoints S B with
    | nil => cases a <;> simp [IsSlowPart, chosenReplacement, hlen, hl]
    | cons x xs =>
      cases xs with
      | nil => cases x <;> simp [IsSlowPart, chosenReplacement, hlen, hl]
      | cons y ys => simp [blockChoices, hlen, hl] at ha

/-- The first points of a part have the same ends of photons as the whole part. -/
theorem count_take_slowPart {B C : PhotonWord} {S : Finset Photon} (h : IsSlowPart S B C)
    (i : Photon) {k : ℕ} (hk : 0 < k) :
    (C.take k).count (.photon i) = (loosePoints S B).count (.photon i) := by
  obtain ⟨x, hB, rfl⟩ | ⟨hB, rfl | rfl | rfl⟩ := h
  · cases k <;> simp_all
  · simp [hB]
  · cases k <;> simp [hB]
  · cases k with
    | zero => simp [hB]
    | succ k => cases k <;> simp [hB]

/-- A part has the ends of photons of the points of the block that belong to no hard photon. -/
theorem count_slowPart {B C : PhotonWord} {S : Finset Photon} (h : IsSlowPart S B C) (i : Photon) :
    C.count (.photon i) = (loosePoints S B).count (.photon i) := by
  obtain ⟨x, hB, rfl⟩ | ⟨hB, rfl | rfl | rfl⟩ := h <;> simp [hB]

/-- All parts together have the ends of the photons that are not hard. -/
theorem count_photon_slowParts {bs cs : List PhotonWord} {S : Finset Photon}
    (h : List.Forall₂ (IsSlowPart S) bs cs) (i : Photon) :
    cs.flatten.count (.photon i) = if i ∈ S then 0 else bs.flatten.count (.photon i) := by
  induction h with
  | nil => simp
  | @cons B C bs cs hBC hrest ih =>
    simp only [List.flatten_cons, List.count_append, count_slowPart hBC, ih]
    by_cases hi : i ∈ S
    · simp [hi, count_loosePoints]
    · simp [hi, count_loosePoints]

/-- A part at a position belongs to the block at this position. -/
theorem exists_split_of_slowParts {S : Finset Photon} {bs p q : List PhotonWord} {C : PhotonWord}
    (h : List.Forall₂ (IsSlowPart S) bs (p ++ C :: q)) :
    ∃ bps B bqs, bs = bps ++ B :: bqs ∧ List.Forall₂ (IsSlowPart S) bps p ∧
      IsSlowPart S B C ∧ List.Forall₂ (IsSlowPart S) bqs q := by
  induction p generalizing bs with
  | nil => cases h with | cons h₁ h₂ => exact ⟨[], _, _, rfl, List.Forall₂.nil, h₁, h₂⟩
  | cons x xs ih =>
    cases h with
    | cons h₁ h₂ =>
      obtain ⟨l, B, r, hb, hl, hB, hr⟩ := ih h₂
      exact ⟨_ :: l, B, r, by simp [hb], List.Forall₂.cons h₁ hl, hB, hr⟩

/-- The first points of a concatenation end in one of its members. -/
theorem exists_split_of_take_flatten {cs : List PhotonWord} {k : ℕ} (hk : 0 < k)
    (hc : k ≤ cs.flatten.length) :
    ∃ p C q j, cs = p ++ C :: q ∧ 0 < j ∧ j ≤ C.length ∧
      k = p.flatten.length + j ∧ cs.flatten.take k = p.flatten ++ C.take j := by
  induction cs generalizing k with
  | nil => simp at hc; omega
  | cons C cs ih =>
    by_cases h : k ≤ C.length
    · exact ⟨[], C, cs, k, rfl, hk, h, by simp,
        by exact List.take_append_of_le_length (l₂ := cs.flatten) h⟩
    · have hk' : 0 < k - C.length := by omega
      have hc' : k - C.length ≤ cs.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hc
        omega
      obtain ⟨p, B, q, j, he, hj, hj', heq, ht⟩ := ih hk' hc'
      refine ⟨C :: p, B, q, j, by rw [he]; rfl, hj, hj', ?_, ?_⟩
      · simp only [List.flatten_cons, List.length_append]; omega
      · simp only [List.flatten_cons, List.take_append, List.take_of_length_le (Nat.le_of_lt
          (not_le.mp h)),
          ht, List.append_assoc]

/-- **The word that is left** satisfies the conditions on the photons, for each choice of the parts.
-/
theorem isClosedCovered_slowParts {S : Finset Photon} {v : PhotonWord} {cs : List PhotonWord}
    (hv : IsClosedCovered v) (hm : (hardBlocks S v).length ≠ 1)
    (hcs : List.Forall₂ (IsSlowPart S) (hardBlocks S v) cs) : IsClosedCovered cs.flatten := by
  have hv' : (hardBlocks S v).flatten = v := flatten_hardBlocks S v
  refine ⟨?_, ?_, ?_⟩
  · cases hb : hardBlocks S v with
    | nil => exact (hv.1 (by simpa [hb] using hv'.symm)).elim
    | cons B bs =>
      rw [hb] at hcs
      cases hcs with
      | @cons _ C _ cs hC _ =>
        obtain ⟨x, _, rfl⟩ | ⟨hB, _⟩ := hC
        · simp
        · exact ((ne_nil_of_closed_block hv hb hm hB).1 rfl).elim
  · intro i
    by_cases hi : i ∈ S
    · simp [count_photon_slowParts hcs, hi]
    · simpa [count_photon_slowParts hcs, hi, hv'] using hv.2.1 i
  · intro e he
    have hk : e + 1 < cs.flatten.length := by unfold lineCount at he; omega
    obtain ⟨p, C, q, j, hq, hj, _, hlen, ht⟩ := exists_split_of_take_flatten (Nat.succ_pos e) hk.le
    rw [hq] at hcs
    obtain ⟨bp, B, bq, hb, hp, hB, hpost⟩ := exists_split_of_slowParts hcs
    have htail : bq ≠ [] := by
      intro hnil
      have hq' : q = [] := by
        have hh := hpost.length_eq; simp [hnil] at hh; exact List.length_eq_zero_iff.mp hh.symm
      have hjC : j < C.length := by
        simp only [hq, hq', List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.length_append] at hk
        omega
      obtain ⟨x, _, rfl⟩ | ⟨hB', _⟩ := hB
      · simp at hjC; omega
      · exact (ne_nil_of_closed_block hv hb hm hB').2 hnil
    obtain ⟨i, hi, hc⟩ := exists_soft_over_boundary hv (p := bp ++ [B]) (q := bq)
      (by simpa [List.append_assoc] using hb) (by simp) htail
    refine ⟨i, ?_⟩
    simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ht, List.count_append, count_photon_slowParts hp, ite_eq_right hi,
      count_take_slowPart hB i hj, count_loosePoints, ite_eq_right hi]
    simpa using hc

/-- The lengths of the lines of a concatenation: `z` for the lines inside the members, and the given
entries for the lines between them. -/
def padLengths {α : Type} (z : α) : List PhotonWord → List α → List α
  | [], _ => []
  | [C], _ => List.replicate (lineCount C) z
  | C :: D :: Cs, r => List.replicate (lineCount C) z ++ r.headD z :: padLengths z (D :: Cs) r.tail

/-- A function can be applied before or after the filling. -/
theorem map_padLengths {α β : Type} (f : α → β) (z : α) (cs : List PhotonWord) (r : List α) :
    (padLengths z cs r).map f = padLengths (f z) cs (r.map f) := by
  induction cs generalizing r with
  | nil => rfl
  | cons C cs ih =>
    cases cs with
    | nil => simp [padLengths]
    | cons D ds => cases r <;> simp [padLengths, ih]

/-- There is one entry for each line of the concatenation. -/
theorem length_padLengths {α : Type} (z : α) (cs : List PhotonWord) (r : List α)
    (hn : ∀ C ∈ cs, C ≠ []) : (padLengths z cs r).length = lineCount cs.flatten := by
  induction cs generalizing r with
  | nil => rfl
  | cons C cs ih =>
    cases cs with
    | nil => simp [padLengths]
    | cons D ds =>
      have hC := List.length_pos_iff.mpr (hn C (by simp))
      have hD := List.length_pos_iff.mpr (hn D (by simp))
      have hh := ih r.tail (fun E hE => hn E (List.mem_cons_of_mem _ hE))
      simp only [padLengths, List.length_append, List.length_replicate, List.length_cons,
        hh, lineCount, List.flatten_cons] at ⊢
      omega

/-- The filling by zeros does not change the sum. -/
theorem sum_padLengths (cs : List PhotonWord) (r : List ℝ) (h : r.length = cs.length - 1) :
    (padLengths 0 cs r).sum = r.sum := by
  induction cs generalizing r with
  | nil => have hr := List.length_eq_zero_iff.mp (by simpa using h); simp [hr, padLengths]
  | cons C cs ih =>
    cases cs with
    | nil => have hr := List.length_eq_zero_iff.mp (by simpa using h); simp [hr, padLengths]
    | cons D ds =>
      cases r with
      | nil => simp at h
      | cons x r =>
        have hr : r.length = (D :: ds).length - 1 := by simp at h ⊢; omega
        simp [padLengths, ih r hr]

/-- The entries for two lists of members with a line between them. -/
theorem padLengths_append {α : Type} (z : α) {p q : List PhotonWord} (hp : p ≠ []) (hq : q ≠ [])
    {r s : List α} (hr : r.length = p.length - 1) (x : α) :
    padLengths z (p ++ q) (r ++ x :: s) = padLengths z p r ++ x :: padLengths z q s := by
  induction p generalizing r with
  | nil => exact (hp rfl).elim
  | cons C ps ih =>
    cases ps with
    | nil =>
      have he := List.length_eq_zero_iff.mp (by simpa using hr)
      subst r
      cases q <;> simp_all [padLengths]
    | cons D ds =>
      cases r with
      | nil => simp at hr
      | cons y r =>
        have he : r.length = (D :: ds).length - 1 := by simp at hr ⊢; omega
        have hh := ih (r := r) (by simp) he
        simp only [List.cons_append] at hh
        simp [padLengths, hh, List.append_assoc]

/-- If all members have one point, there is nothing to fill. -/
theorem padLengths_of_length_one {α : Type} (z : α) (cs : List PhotonWord) (r : List α)
    (hc : ∀ C ∈ cs, C.length = 1) (hr : r.length = cs.length - 1) : padLengths z cs r = r := by
  induction cs generalizing r with
  | nil => simpa [padLengths] using (List.length_eq_zero_iff.mp (by simpa using hr) : r = []).symm
  | cons C cs ih =>
    have hC : lineCount C = 0 := by unfold lineCount; rw [hc C (by simp)]
    cases cs with
    | nil =>
      have he := List.length_eq_zero_iff.mp (by simpa using hr)
      simp [he, padLengths, hC]
    | cons D ds =>
      cases r with
      | nil => simp at hr
      | cons x r =>
        have he : r.length = (D :: ds).length - 1 := by simp at hr ⊢; omega
        simp [padLengths, hC, ih r (fun E hE => hc E (List.mem_cons_of_mem _ hE)) he]

/-- The lengths of the lines of a concatenation as a function: zero inside the members. -/
def paddedLength (cs : List PhotonWord) (r : BoundaryLines cs → ℝ) (e : ℕ) : ℝ :=
  (padLengths 0 cs (List.ofFn r)).getD e 0

/-- These lengths are measurable functions of the given ones. -/
theorem measurable_paddedLength (cs : List PhotonWord) (e : ℕ) :
    Measurable (fun r => paddedLength cs r e) := by
  let labels := padLengths (none : Option (BoundaryLines cs)) cs (List.ofFn some)
  have hh (r : BoundaryLines cs → ℝ) :
      paddedLength cs r e = ((labels.getD e none).map r).getD 0 := by
    let decode : Option (BoundaryLines cs) → ℝ := fun a => (a.map r).getD 0
    change _ = decode (labels.getD e none)
    rw [← List.getD_map (l := labels) (d := none) decode]
    change _ = ((padLengths none cs (List.ofFn some)).map decode).getD e (decode none)
    rw [map_padLengths]
    simp [paddedLength, decode, List.map_ofFn, Function.comp_def]
  simp_rw [hh]
  cases labels.getD e none with
  | none => exact measurable_const
  | some i => exact measurable_pi_apply i

/-- These lengths are not negative. -/
theorem paddedLength_nonneg (cs : List PhotonWord) {r : BoundaryLines cs → ℝ}
    (hr : r ∈ orth (BoundaryLines cs)) : ∀ e, 0 ≤ paddedLength cs r e := by
  have h (cs : List PhotonWord) (rs : List ℝ) (hrs : ∀ x ∈ rs, 0 ≤ x) : ∀ x ∈ padLengths 0 cs rs,
      0 ≤ x := by
    induction cs generalizing rs with
    | nil => simp [padLengths]
    | cons C cs ih =>
      cases cs with
      | nil => simp [padLengths]
      | cons D ds =>
        cases rs with
        | nil =>
          have hh := ih [] (by simp)
          intro x hx
          simp only [padLengths, List.headD_nil, List.tail_nil, List.mem_append, List.mem_replicate,
            List.mem_cons] at hx
          rcases hx with ⟨_, rfl⟩ | rfl | h
          · exact le_rfl
          · exact le_rfl
          · exact hh _ h
        | cons x rs =>
          have hh := ih rs (fun a ha => hrs a (by simp [ha]))
          simpa [padLengths, or_imp, forall_and, hrs x (by simp)] using hh
  have h' : ∀ x ∈ List.ofFn r, 0 ≤ x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (mem_orth.mp hr i).le
  intro e
  unfold paddedLength
  by_cases he : e < (padLengths (0 : ℝ) cs (List.ofFn r)).length
  · rw [List.getD_eq_getElem _ _ he]
    exact h cs (List.ofFn r) h' _ (List.getElem_mem _)
  · simp [Nat.le_of_not_lt he]

/-- The sum of these lengths is the sum of the given ones. -/
theorem sum_paddedLength (cs : List PhotonWord) (hn : ∀ C ∈ cs, C ≠ []) (r : BoundaryLines cs → ℝ) :
    (∑ j ∈ Finset.range (lineCount cs.flatten), paddedLength cs r j) = ∑ i, r i := by
  let l := padLengths (0 : ℝ) cs (List.ofFn r)
  have hl : l.length = lineCount cs.flatten := length_padLengths 0 cs _ hn
  have hsum (l' : List ℝ) : (∑ j ∈ Finset.range l'.length, l'.getD j 0) = l'.sum := by
    induction l' with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
        List.sum_cons, ih, add_comm]
  rw [← hl]
  change (∑ j ∈ Finset.range l.length, l.getD j 0) = _
  rw [hsum]
  simpa only [l, List.sum_ofFn] using sum_padLengths cs (List.ofFn r) (by simp)

/-- The parts together have the other points of the word that are not unit points. -/
theorem count_slowParts {bs cs : List PhotonWord} {S : Finset Photon}
    (h : List.Forall₂ (IsSlowPart S) bs cs) (x : Point 4) (hx : ¬IsHardPoint S x)
    (hxu : x ≠ .unit) : cs.flatten.count x = bs.flatten.count x := by
  induction h with
  | nil => simp
  | @cons B C bs cs hBC _ ih =>
    have hl : (loosePoints S B).count x = B.count x := List.count_filter (by simp [hx])
    have hh : C.count x = (loosePoints S B).count x := by
      obtain ⟨y, hB, rfl⟩ | ⟨hB, rfl | rfl | rfl⟩ := hBC <;> simp [hB, List.count_cons, Ne.symm hxu]
    simp only [List.flatten_cons, List.count_append, hh, hl, ih]

/-- The word that is left has closed indices. -/
theorem hasClosedIndices_slowParts {S : Finset Photon} {v : PhotonWord} {cs : List PhotonWord}
    {F : List (Factor ℝ)} {pr ki : Letter ℝ} (hv : IsClosedCovered v)
    (hm : (hardBlocks S v).length ≠ 1) (hcs : List.Forall₂ (IsSlowPart S) (hardBlocks S v) cs)
    (hF : HasClosedIndices F pr ki v) : HasClosedIndices F pr ki cs.flatten := by
  have hv' : (hardBlocks S v).flatten = v := flatten_hardBlocks S v
  apply hasClosedIndices_of_low (isClosedCovered_slowParts hv hm hcs) hF.1
  intro q hq
  have hp := (count_slowParts hcs .external (by simp [IsHardPoint]) (by simp)).trans
      (congrArg (List.count .external) hv')
  have hk := (count_slowParts hcs .transfer (by simp [IsHardPoint]) (by simp)).trans
      (congrArg (List.count .transfer) hv')
  simpa only [countF_append, countF_pointFactors_of_lt_two _ hq, hp, hk] using hF.2 q

end WordIntegral

end

end QED.FourLoop.GroupV.Word

end
