/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions
public import QED.DimReg.FormalTraceList
public import QED.FourLoop.ProperTime.GaussianWick
public import Mathlib.Data.List.InsertIdx
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Words: insertion of a point, indices, and the mean as a polynomial

* `insertIdx_eq_take_append_drop`, `lineCount_insertPoint`, `photonsOver_insertUnit`: a word with a
  new point.
* `countF_pointFactors_photon`, `countF_pointFactors_of_lt_two`, `countF_pointFactors_of_six_le`:
  how often an index occurs in the factors of the points. By `hasClosedIndices_of_low` a word has
  closed indices (`HasClosedIndices`) if this is true for the indices 0 and 1, and this is so for
  the outer factors of the three projections (`IsOuterFactor.hasClosedIndices`,
  `hasClosedIndices_rest`, `hasClosedIndices_charge`).
* `exists_polynomial_traceMoment`: the mean of a word is a polynomial in the lengths of the lines
  and the inverse of the determinant of the Gaussian matrix.
* `measurable_gaussianWeight_mul_traceMoment`: the integrand of a word is measurable in the lengths
  of all lines, also where the Gaussian matrix is singular.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-! ### A point inserted into a word -/

/-- An insertion splits the list at its position. -/
theorem insertIdx_eq_take_append_drop {α : Type*} (l : List α) (x : α) (p : ℕ) (hp : p ≤ l.length) :
    l.insertIdx p x = l.take p ++ x :: l.drop p := by
  induction p generalizing l with
  | zero => simp
  | succ p ih =>
    cases l with
    | nil => simp at hp
    | cons y l =>
      have h : p ≤ l.length := by simpa using hp
      simp [List.insertIdx_succ_cons, ih l h]

/-- An insertion between the two parts of a concatenation. -/
theorem insertIdx_length_append {α : Type*} (p q : List α) (x : α) :
    (p ++ q).insertIdx p.length x = p ++ x :: q := by
  simp [insertIdx_eq_take_append_drop]

/-- A point inserted into a line adds one line. -/
theorem lineCount_insertPoint (v : PhotonWord) (x : Point 4) {e : ℕ} (he : e < lineCount v) :
    lineCount (insertPoint x v e) = lineCount v + 1 := by
  have hp : e + 1 ≤ v.length := by unfold lineCount at he; omega
  unfold lineCount at he ⊢
  rw [insertPoint, List.length_insertIdx_of_le_length hp]
  omega

/-- A new unit point changes only the position in the count of the photon points. -/
theorem count_take_insertIdx_unit (v : PhotonWord) (p k : ℕ) (i : Photon) :
    ((v.insertIdx p .unit).take k).count (.photon i) =
      (v.take (if p < k then k - 1 else k)).count (.photon i) := by
  induction p generalizing v k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ p ih =>
    cases v with
    | nil => simp
    | cons x v =>
      cases k with
      | zero => simp
      | succ k =>
        by_cases h : p < k
        · simp only [List.insertIdx_succ_cons, List.take_succ_cons,
            ite_eq_left (Nat.succ_lt_succ h), Nat.succ_sub_one]
          cases k with
          | zero => omega
          | succ k =>
            simp only [List.take_succ_cons, List.count_cons, ih, ite_eq_left h, Nat.succ_sub_one]
        · simp only [List.insertIdx_succ_cons, List.take_succ_cons,
            ite_eq_right (Nat.succ_lt_succ_iff.not.mpr h), List.count_cons, ih, ite_eq_right h]

/-- The photons over the lines of a word with a new unit point in line `e`. -/
theorem photonsOver_insertUnit (v : PhotonWord) (e k : ℕ) :
    photonsOver (insertPoint .unit v e) k = photonsOver v (if e < k then k - 1 else k) := by
  ext i
  simp only [photonsOver, insertPoint, Finset.mem_filter, Finset.mem_univ, true_and,
    count_take_insertIdx_unit]
  by_cases h : e < k
  · rw [ite_eq_left (Nat.succ_lt_succ h), ite_eq_left h, show k + 1 - 1 = k - 1 + 1 by omega]
  · rw [ite_eq_right (mt Nat.lt_of_succ_lt_succ h), ite_eq_right h]

/-! ### The indices of a word -/

/-- The factors of the points use only the first six indices. -/
theorem countF_pointFactors_of_six_le (v : PhotonWord) {pr ki : Letter ℝ} {q : ℕ} (hq : 6 ≤ q)
    (hp : pr ≠ .idx q) (hk : ki ≠ .idx q) : countF q (v.flatMap (pointFactors pr ki)) = 0 := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, countF_append, ih, add_zero]
    cases x with
    | photon i =>
      have h : 2 + i.val ≠ q := by have := i.isLt; omega
      simp [pointFactors, h]
    | unit => simp [pointFactors]
    | external => cases pr <;> simp_all [pointFactors]
    | transfer => cases ki <;> simp_all [pointFactors]

/-- The index of a photon occurs once at each of its ends. -/
theorem countF_pointFactors_photon (v : PhotonWord) (i : Photon) {pr ki : Letter ℝ}
    (hp : pr ≠ .idx (2 + i.val)) (hk : ki ≠ .idx (2 + i.val)) :
    countF (2 + i.val) (v.flatMap (pointFactors pr ki)) = v.count (.photon i) := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, countF_append, ih]
    cases x with
    | photon j =>
      by_cases h : j = i
      · subst j; simp [pointFactors, add_comm]
      · have hj : j.val ≠ i.val := fun he => h (Fin.ext he)
        simp [pointFactors, h, hj]
    | unit => simp [pointFactors]
    | external => cases pr <;> simp_all [pointFactors]
    | transfer => cases ki <;> simp_all [pointFactors]

/-- The indices 0 and 1 occur only at the external points and at the points of the transfer. -/
theorem countF_pointFactors_of_lt_two (v : PhotonWord) {q : ℕ} (hq : q < 2) (pr ki : Letter ℝ) :
    countF q (v.flatMap (pointFactors pr ki)) =
      (if pr = .idx q then v.count .external else 0) + (if ki = .idx q then v.count .transfer else
          0) := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, countF_append, ih]
    cases x with
    | photon i =>
      have hi : 2 + i.val ≠ q := by omega
      simp [pointFactors, hi]
    | unit => simp [pointFactors]
    | external =>
      cases pr with
      | vec x => simp [pointFactors]
      | idx n => by_cases h : n = q <;> simp [pointFactors, h]; omega
    | transfer =>
      cases ki with
      | vec x => simp [pointFactors]
      | idx n => by_cases h : n = q <;> simp [pointFactors, h]; omega

/-- If the indices 0 and 1 occur twice or not at all, a word in which each photon has two ends has
closed indices. -/
theorem hasClosedIndices_of_low {v : PhotonWord} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hv : IsClosedCovered v) (hn : ∀ q, 2 ≤ q → countF q F = 0 ∧ pr ≠ .idx q ∧ ki ≠ .idx q)
    (hl : ∀ q < 2, countF q (F ++ v.flatMap (pointFactors pr ki)) = 0 ∨ countF q (F ++
        v.flatMap (pointFactors pr ki)) = 2) :
    HasClosedIndices F pr ki v := by
  refine ⟨hn, fun q => ?_⟩
  by_cases hq : q < 2
  · exact hl q hq
  · obtain ⟨hF, hp, hk⟩ := hn q (by omega)
    rw [countF_append, hF, zero_add]
    by_cases hq' : 6 ≤ q
    · exact Or.inl (countF_pointFactors_of_six_le v hq' hp hk)
    · let i : Photon := ⟨q - 2, by omega⟩
      have hi : q = 2 + i.val := by dsimp [i]; omega
      rw [hi] at hp hk ⊢
      rw [countF_pointFactors_photon v i hp hk]
      exact hv.2.1 i

/-- The outer factors of the vertex projection close the indices 0 and 1. -/
theorem IsOuterFactor.hasClosedIndices {v : PhotonWord} {F : List (Factor ℝ)} {a : Letter ℝ}
    (hv : IsClosedCovered v) (h : IsOuterFactor v F a) : HasClosedIndices F (.idx 0) a v := by
  obtain ⟨ha, hp, ⟨hk, hF⟩ | ⟨hk, hF⟩⟩ := h
  · simp only [restOuterFactors, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases ha with rfl | rfl <;> rcases hF with rfl | rfl | rfl | rfl | rfl <;>
      apply hasClosedIndices_of_low hv
    all_goals first
      | intro q hq
        have h0 : (0 : ℕ) ≠ q := by omega
        have h1 : (1 : ℕ) ≠ q := by omega
        simp [restFactor, externalFactor, h0, h1]
      | intro q hq
        rw [countF_append, countF_pointFactors_of_lt_two v hq]
        interval_cases q <;> simp [hp, hk, externalFactor, restFactor]
  · simp only [transferOuterFactors, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases ha with rfl | rfl <;> rcases hF with rfl | rfl <;> apply hasClosedIndices_of_low hv
    all_goals first
      | intro q hq
        have h0 : (0 : ℕ) ≠ q := by omega
        have h1 : (1 : ℕ) ≠ q := by omega
        simp [restFactor, externalFactor, h0, h1]
      | intro q hq
        rw [countF_append, countF_pointFactors_of_lt_two v hq]
        interval_cases q <;> simp [hp, hk, externalFactor, restFactor]

/-- The self-energy at rest uses neither of the indices 0 and 1. -/
theorem hasClosedIndices_rest {v : PhotonWord} (hv : IsClosedCovered v)
    (hpr : v.count .external = 0) (hki : v.count .transfer = 0) :
    HasClosedIndices [restFactor] (.idx 0) (.idx 1) v := by
  apply hasClosedIndices_of_low hv
  · intro q hq
    have h0 : (0 : ℕ) ≠ q := by omega
    have h1 : (1 : ℕ) ≠ q := by omega
    simp [restFactor, h0, h1]
  · intro q hq
    simp [restFactor, countF_pointFactors_of_lt_two v hq, hpr, hki]

/-- The outer factor and the letters of the charge projection leave no open index. -/
theorem hasClosedIndices_charge {v : PhotonWord} (hv : IsClosedCovered v)
    (hki : v.count .transfer = 0) : HasClosedIndices [restFactor] (.vec 1) (.idx 1) v := by
  apply hasClosedIndices_of_low hv
  · intro q hq
    have h1 : (1 : ℕ) ≠ q := by omega
    simp [restFactor, h1]
  · intro q hq
    simp [restFactor, countF_pointFactors_of_lt_two v hq, hki]

/-! ### Words that have only photon ends, and factors without means -/

/-- A word of photon ends is as long as the sum of the numbers of ends. -/
theorem length_eq_sum_count (W : PhotonWord) (hW : ∀ z ∈ W, ∃ i : Photon, z = .photon i) :
    W.length = ∑ i : Photon, W.count (.photon i) := by
  induction W with
  | nil => simp
  | cons z W ih =>
    obtain ⟨j, rfl⟩ := hW z (by simp)
    rw [List.length_cons, ih (fun a ha => hW a (by simp [ha]))]
    simp only [List.count_cons, beq_iff_eq, Point.photon.injEq, Finset.sum_add_distrib]
    simp

/-- The indices in a word that has only photon ends. -/
theorem countF_pointFactors_of_photons (W : PhotonWord) (hW : ∀ z ∈ W, ∃ i : Photon, z = .photon i)
    (pr ki : Letter ℝ) (q : ℕ) :
    countF q (W.flatMap (pointFactors pr ki)) =
      if hq : 2 ≤ q ∧ q < 6 then W.count (.photon ⟨q - 2, by omega⟩) else 0 := by
  induction W with
  | nil => split <;> simp
  | cons x W ih =>
    obtain ⟨i, rfl⟩ := hW x (by simp)
    have ih' := ih (fun z hz => hW z (by simp [hz]))
    simp only [List.flatMap_cons, countF_append, pointFactors, countF_idx, countF_nil, zero_add,
        ih']
    have hi := i.isLt
    change i.val < 4 at hi
    by_cases hq : 2 ≤ q ∧ q < 6
    · rw [dite_eq_left hq, dite_eq_left hq, List.count_cons]
      have he : (i = (⟨q - 2, by omega⟩ : Photon)) ↔ 2 + i.val = q :=
        ⟨fun h => by
          have hh : i.val = q - 2 := congrArg Fin.val h
          omega,
          fun h => Fin.ext (by change i.val = q - 2; omega)⟩
      simp [beq_iff_eq, he, add_comm]
    · rw [dite_eq_right hq, dite_eq_right hq, ite_eq_right (show 2 + i.val ≠ q by omega)]

/-- For the scale zero all means are zero. -/
theorem wordFactors_zero (W : PhotonWord) (pr ki : Letter ℝ) (t : Times) (s : Fin (lineCount W) → ℝ)
    (σ : Equiv.Perm (Fin (lineCount W))) :
    wordFactors W pr ki t 0 s σ = wordFactorsWithMeans W pr ki (fun _ => 0) σ := by
  simp [wordFactors, wordFactorsWithMeans, lineNumerator]

/-! ### The mean of a word as a polynomial -/

/-- A map of the vectors commutes with the expansion of the factors in a trace. -/
private theorem ev_map_over {V W R : Type*} [CommRing R] (f : V → W) (m : R)
    (w : List (Factor V)) (g : List (Letter W) → R) :
    ev g m (w.map (Factor.over f)) = ev (g ∘ List.map (Letter.on f)) m w := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | site z =>
      rw [List.map_cons, Factor.over, ev_site, ev_site, ih]
      rfl
    | prop x =>
      rw [List.map_cons, Factor.over, ev_prop, ev_prop, ih]
      rfl

/-- A map of the ring of scalars acts on the coefficients and on the vectors of a trace. -/
private theorem map_wordTrace_over {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) (w : List (Factor R)) :
    f (wordTrace d (fun x y => -(x * y)) 1 w) =
      wordTrace (f d) (fun x y => -(x * y)) 1 (w.map (Factor.over f)) := by
  rw [map_wordTrace, map_one, wordTrace_eq_ev, wordTrace_eq_ev, ev_map_over]
  apply ev_congr
  intro l _
  exact letterTrace_on (f d) f l (fun x y _ _ => by simp)

open MvPolynomial

/-- Polynomials in the lengths of the lines and in one more variable for the inverse of the
determinant. -/
abbrev LengthPolynomial (v : PhotonWord) := MvPolynomial (Option (Fin (lineCount v))) ℝ

/-- The values of the variables: the lengths, and the inverse of the determinant of the Gaussian
matrix. -/
def lengthValues (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ) :
    Option (Fin (lineCount v)) → ℝ
  | none => (gram v t s).det⁻¹
  | some e => s e

/-- The Gaussian matrix with the lengths as variables. -/
private def lengthGram (v : PhotonWord) (t : Times) : Matrix Photon Photon (LengthPolynomial v) :=
  Matrix.of fun i j => C (diagonal (photonTime v t) i j) +
    ∑ e : Fin (lineCount v), X (some e) * C (lineVector v e i * lineVector v e j)

/-- At the lengths `s` this is the Gaussian matrix. -/
private theorem eval_lengthGram (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ) :
    (eval (lengthValues v t s)).mapMatrix (lengthGram v t) = gram v t s := by
  ext i j
  simp [lengthGram, lengthValues, gram, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, vecMulVec_apply]

/-- The inverse of the Gaussian matrix is a matrix of polynomials in the lengths and the inverse of
the determinant. -/
private theorem eval_inv_lengthGram (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ) :
    (eval (lengthValues v t s)).mapMatrix ((X none : LengthPolynomial v) • (lengthGram v
        t).adjugate) =
      (gram v t s)⁻¹ := by
  let f := eval (lengthValues v t s)
  ext i j
  change f (X none * (lengthGram v t).adjugate i j) = (gram v t s)⁻¹ i j
  have hAdj : f ((lengthGram v t).adjugate i j) = (gram v t s).adjugate i j := by
    have h := f.map_adjugate (lengthGram v t)
    rw [show f.mapMatrix (lengthGram v t) = gram v t s from eval_lengthGram v t s] at h
    exact congrArg (fun M : Matrix Photon Photon ℝ => M i j) h
  rw [map_mul, hAdj, inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  simp [f, lengthValues]

/-- The factors of a word for a pairing, with polynomials as the means of the lines. -/
private def lengthWordFactors (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (m : Fin (lineCount v) → LengthPolynomial v) (σ : Equiv.Perm (Fin (lineCount v))) :
    List (Factor (LengthPolynomial v)) :=
  F.map (Factor.over C) ++ (List.ofFn fun k : Fin v.length =>
    (if h : k.val < lineCount v then
      let e : Fin (lineCount v) := ⟨k.val, h⟩
      [if σ e = e then .prop (m e) else .site (.idx (2 + 4 + (min e (σ e)).val))]
      else []) ++ (pointFactors pr ki (v.get k)).map (Factor.over C)).reverse.flatten

/-- At the lengths `s` these are the factors of the word. -/
private theorem eval_lengthWordFactors (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (m : Fin (lineCount v) → LengthPolynomial v) (σ : Equiv.Perm (Fin (lineCount v)))
    (t : Times) (s : Fin (lineCount v) → ℝ)
    (hm : ∀ e, eval (lengthValues v t s) (m e) = lineMean v t s e) :
    (lengthWordFactors v F pr ki m σ).map (Factor.over (eval (lengthValues v t s))) =
      F ++ wordFactors v pr ki t 1 s σ := by
  have hfixed (l : List (Factor ℝ)) :
      (l.map (Factor.over C)).map (Factor.over (eval (lengthValues v t s))) = l := by
    rw [List.map_map]
    calc
      _ = l.map id := by
        apply List.map_congr_left
        rintro (⟨x | q⟩ | x) _
        all_goals simp [Factor.over, Letter.on]
      _ = l := List.map_id l
  simp only [lengthWordFactors, wordFactors, List.map_append, hfixed, List.map_flatten,
      List.map_reverse,
    List.map_ofFn]
  congr 1
  apply congrArg (fun g : Fin v.length → List (Factor ℝ) => (List.ofFn g).reverse.flatten)
  funext k
  simp only [Function.comp_apply, List.map_append, hfixed]
  split
  · rename_i h
    by_cases he : σ ⟨k.val, h⟩ = ⟨k.val, h⟩ <;>
      simp [lineNumerator, Factor.over, Letter.on, he, hm]
  · rfl

/-- **The mean of a word is a polynomial** in the lengths of the lines and the inverse of the
determinant. -/
theorem exists_polynomial_traceMoment (v : PhotonWord) (d : ℝ) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (t : Times) :
    ∃ p : LengthPolynomial v, ∀ s, eval (lengthValues v t s) p = traceMoment v d F pr ki t 1 s := by
  let B : Matrix Photon Photon (LengthPolynomial v) := (X none : LengthPolynomial v) • (lengthGram v
      t).adjugate
  let b (i : Photon) : LengthPolynomial v := ∑ e : Fin (lineCount v), X (some e) *
      C (lineVector v e i)
  let H (a : Times) (z : Photon → LengthPolynomial v) := (C ∘ a) ⬝ᵥ (B *ᵥ z)
  let m (e : Fin (lineCount v)) : LengthPolynomial v := 1 - H (lineVector v e) b
  refine ⟨∑ σ ∈ pairings (lineCount v),
    (∏ e, if e < σ e then H (lineVector v e) (C ∘ lineVector v (σ e)) * C (1 / 2) else 1) *
      wordTrace (C d) (fun x y => -(x * y)) 1 (lengthWordFactors v F pr ki m σ), ?_⟩
  intro s
  let f := eval (lengthValues v t s)
  have hB : f.mapMatrix B = (gram v t s)⁻¹ := eval_inv_lengthGram v t s
  have hb : f ∘ b = source v s := by
    funext i
    simp [f, b, source, lengthValues, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hC (a : Times) : f ∘ C ∘ a = a := by
    funext i
    simp [Function.comp_def, f]
  have hH (a : Times) (z : Photon → LengthPolynomial v) : f (H a z) = gramInv v t s a (f ∘ z) := by
    change f ((C ∘ a) ⬝ᵥ (B *ᵥ z)) = _
    rw [f.map_dotProduct, hC, gramInv]
    congr 1
    funext i
    rw [Function.comp_apply, f.map_mulVec]
    change (f.mapMatrix B *ᵥ (f ∘ z)) i = _
    rw [hB]
  have hm (e : Fin (lineCount v)) : f (m e) = lineMean v t s e := by
    change f (1 - H (lineVector v e) b) = _
    rw [map_sub, map_one, hH, hb, lineMean]
  change f _ = _
  simp only [map_sum, map_mul, map_prod, apply_ite f, map_one, map_wordTrace_over, traceMoment, hH,
      hC]
  apply Finset.sum_congr rfl
  intro σ _
  rw [eval_lengthWordFactors v F pr ki m σ t s hm]
  simp only [f, eval_C, div_eq_mul_inv, one_mul]

/-- The integrand of a word is measurable in the lengths of all lines. -/
theorem measurable_gaussianWeight_mul_traceMoment (v : PhotonWord) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    Measurable (fun s => gaussianWeight v d t 1 s * traceMoment v d F pr ki t 1 s) := by
  obtain ⟨p, hp⟩ := exists_polynomial_traceMoment v d F pr ki t
  have hA : Continuous (fun s : Fin (lineCount v) → ℝ => gram v t s) :=
    continuous_const.add (continuous_finsetSum _ fun e _ =>
      (continuous_apply e).smul continuous_const)
  have hv : Measurable (lengthValues v t) := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases i with
    | none => exact hA.matrix_det.measurable.inv
    | some e => exact measurable_pi_apply e
  have hsrc : Measurable (fun s : Fin (lineCount v) → ℝ => source v s) :=
    (continuous_finsetSum _ fun e _ => (continuous_apply e).smul continuous_const).measurable
  have hInv : Measurable (fun s : Fin (lineCount v) → ℝ => (gram v t s)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact hA.matrix_det.measurable.inv.smul hA.matrix_adjugate.measurable
  have hQ : Measurable (exponent v t) := by
    unfold exponent gramInv dotProduct Matrix.mulVec
    refine Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hsrc).mul ?_
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hInv)).mul
      ((measurable_pi_apply j).comp hsrc)
  have hw : Measurable (fun s : Fin (lineCount v) → ℝ => (gram v t s).det ^ (-d / 2) *
      Real.exp (-exponent v t s)) :=
    (hA.matrix_det.measurable.pow_const _).mul (Real.measurable_exp.comp hQ.neg)
  have hm : Measurable (fun s => eval (lengthValues v t s) p) :=
    (MvPolynomial.continuous_eval p).measurable.comp hv
  convert hw.mul hm using 1
  funext s
  simp [gaussianWeight, hp]

end

end QED.FourLoop.GroupV.Word

end
