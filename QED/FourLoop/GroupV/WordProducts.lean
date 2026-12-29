/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Words
public import QED.DimReg.FormalTraceInner

/-!
# The renormalized moment as a finite sum of products of words

The renormalized moment is a polynomial in the values of the self-energy and vertex words. Here it
is written as a finite sum of products of integrals of words, in which the factors have disjoint
photons and the coefficients depend on the dimension only (`isWordSum_renormalizedMoment`). A
self-energy word with `n` photons and `j` unit points has `2 n - 1 + j` lines, and a unit point
stands for one power of the mass shift, which has one line less than twice its number of photons. So
a product with all four photons has at most nine lines.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF countF_append)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- **A piece**: a word of points with the outer factor of its trace and the letters of the external
vertex and of the transfer point. -/
structure Piece where
  /-- The points of the word. -/
  v : List (Point 4)
  /-- The outer factor in the trace. -/
  F : List (Factor ℝ)
  /-- The letter of the external vertex. -/
  pr : Letter ℝ
  /-- The letter of the transfer point. -/
  ki : Letter ℝ

/-- **The names of the indices are free**: no index occurs more than twice, and none has a name from
`6` on, which are the names for the pairs of lines. -/
def HasFreeIndices (v : List (Point 4)) (F : List (Factor ℝ)) (pr ki : Letter ℝ) : Prop :=
  ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) ≤ 2 ∧
    (6 ≤ q → countF q (F ++ v.flatMap (pointFactors pr ki)) = 0)

/-- The photons of a piece. -/
def Piece.photons (x : Piece) : Finset Photon := Finset.univ.filter fun i => Point.photon i ∈ x.v

/-- The value of a piece: the integral of its word times the parameters of its photons. -/
def Piece.value (x : Piece) (d : ℝ) (t : Times) : ℝ :=
  (∏ i ∈ x.photons, t i) * wordIntegral x.v d t 1 x.F x.pr x.ki

/-- Both ends of each photon are in the piece, each line is under a photon, and the names of the
indices are free. -/
def Piece.IsAdmissible (x : Piece) : Prop :=
  x.v ≠ [] ∧ (∀ i, x.v.count (.photon i) = 0 ∨ x.v.count (.photon i) = 2) ∧
    (∀ e < lineCount x.v, (photonsOver x.v e).Nonempty) ∧ HasFreeIndices x.v x.F x.pr x.ki

/-- **The pieces `B` form a product with the photons `U`**: each photon is in exactly one piece, and
together they have at most `2 * U.card + n` lines. -/
def IsWordProduct (U : Finset Photon) (n : ℤ) (B : List Piece) : Prop :=
  (∀ x ∈ B, x.IsAdmissible) ∧ B.Pairwise (fun x y => Disjoint x.photons y.photons) ∧ (∀ i, i ∈ U ↔
      ∃ x ∈ B, i ∈ x.photons) ∧
    (B.map fun x => (lineCount x.v : ℤ)).sum ≤ 2 * U.card + n

/-- **A rational coefficient**: a polynomial in the dimension, divided by a power of
`(d - 1) * (d - 2)`, for the dimensions from `4` on. The denominator comes from the projection to
the magnetic moment. -/
def IsRationalCoefficient (a : ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (p : Polynomial ℝ), ∀ d, 4 ≤ d → ((d - 1) * (d - 2)) ^ N * a d = p.eval d

/-- A constant is a rational coefficient. -/
private theorem isRationalCoefficient_const (c : ℝ) : IsRationalCoefficient fun _ => c :=
  ⟨0, Polynomial.C c, by simp⟩

/-- The product of two rational coefficients is a rational coefficient. -/
private theorem IsRationalCoefficient.mul {a b : ℝ → ℝ} (ha : IsRationalCoefficient a)
    (hb : IsRationalCoefficient b) : IsRationalCoefficient fun d => a d * b d := by
  obtain ⟨N, p, hp⟩ := ha
  obtain ⟨M, q, hq⟩ := hb
  refine ⟨N + M, p * q, fun d hd => ?_⟩
  rw [Polynomial.eval_mul, ← hp d hd, ← hq d hd]
  ring

/-- **A finite sum of products of words** with the photons `U` and at most `2 * U.card + n` lines in
each product, in all dimensions from `4` on. The coefficients are rational functions of the
dimension and do not depend on the photon parameters. -/
def IsWordSum (U : Finset Photon) (n : ℤ) (f : ℝ → Times → ℂ) : Prop :=
  ∃ m : ℕ, ∃ a : Fin m → ℝ → ℝ, ∃ B : Fin m → List Piece,
    (∀ i, IsRationalCoefficient (a i) ∧ IsWordProduct U n (B i)) ∧
    ∀ d, 4 ≤ d → ∀ t ∈ orth Photon, f d t = ((∑ i, a i d * ((B i).map fun x => x.value d t).prod :
        ℝ) : ℂ)

/-- Each coefficient of the series is a finite sum of products of words. -/
def IsSeriesWordSum (n : ℤ) (f : ℝ → Times → Series) : Prop := ∀ U, IsWordSum U n fun d t => f d t U

/-- A finite family of products can be enumerated by a finite ordinal. -/
private theorem isWordSum_of_fintype {J : Type} [Fintype J] {U : Finset Photon} {n : ℤ}
    {f : ℝ → Times → ℂ} (a : J → ℝ → ℝ) (B : J → List Piece)
    (h : ∀ i, IsRationalCoefficient (a i) ∧ IsWordProduct U n (B i))
    (hf : ∀ d, 4 ≤ d → ∀ t ∈ orth Photon,
      f d t = ((∑ i, a i d * ((B i).map fun x => x.value d t).prod : ℝ) : ℂ)) :
    IsWordSum U n f := by
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, a ∘ e, B ∘ e, fun i => h (e i), ?_⟩
  intro d hd t ht
  rw [hf d hd t ht]
  exact congrArg Complex.ofReal (e.sum_comp _).symm

/-- The empty family represents zero for any photons and any bound. -/
private theorem isWordSum_zero (U : Finset Photon) (n : ℤ) : IsWordSum U n 0 := by
  refine isWordSum_of_fintype (J := Fin 0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) ?_
  simp

/-- Adding two expansions uses the disjoint sum of their index types. -/
private theorem isWordSum_add {U : Finset Photon} {n : ℤ} {f g : ℝ → Times → ℂ}
    (hf : IsWordSum U n f) (hg : IsWordSum U n g) : IsWordSum U n (f + g) := by
  obtain ⟨m, a, B, hB, hf⟩ := hf
  obtain ⟨k, b, C, hC, hg⟩ := hg
  refine isWordSum_of_fintype (Sum.elim a b) (Sum.elim B C) (Sum.rec hB hC) ?_
  intro d hd t ht
  simp [Fintype.sum_sum_type, hf d hd t ht, hg d hd t ht]

/-- Multiplication by a rational coefficient only changes the coefficients. -/
private theorem isWordSum_scale {U : Finset Photon} {n : ℤ} {f : ℝ → Times → ℂ}
    (hf : IsWordSum U n f) {a : ℝ → ℝ} (ha : IsRationalCoefficient a) :
    IsWordSum U n (fun d t => (a d : ℂ) * f d t) := by
  obtain ⟨m, b, B, hB, hf⟩ := hf
  refine ⟨m, fun i d => a d * b i d, B, fun i => ⟨ha.mul (hB i).1, (hB i).2⟩, ?_⟩
  intro d hd t ht
  dsimp only
  rw [hf d hd t ht, ← Complex.ofReal_mul, Finset.mul_sum]
  simp only [mul_assoc]

/-- A finite sum at a common line bound has a finite expansion. -/
private theorem isWordSum_sum {J : Type} {U : Finset Photon} {n : ℤ} (s : Finset J)
    (f : J → ℝ → Times → ℂ) (h : ∀ i ∈ s, IsWordSum U n (f i)) :
    IsWordSum U n (fun d t => ∑ i ∈ s, f i d t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using isWordSum_zero U n
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Pi.add_def] using
      isWordSum_add (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A sum of two series has the larger bound. -/
theorem IsSeriesWordSum.add {n : ℤ} {f g : ℝ → Times → Series} (hf : IsSeriesWordSum n f) (hg :
    IsSeriesWordSum n g) :
    IsSeriesWordSum n (f + g) := fun U => isWordSum_add (hf U) (hg U)

/-- The negative of a series has the same bound. -/
theorem IsSeriesWordSum.neg {n : ℤ} {f : ℝ → Times → Series} (hf : IsSeriesWordSum n f) :
    IsSeriesWordSum n (-f) := fun U => by
  simpa using isWordSum_scale (hf U) (a := fun _ => -1) (isRationalCoefficient_const _)

/-- Concatenating products with disjoint photons adds the bounds for their numbers of lines. -/
private theorem isWordProduct_append {U V : Finset Photon} {n m : ℤ} {B C : List Piece}
    (hB : IsWordProduct U n B) (hC : IsWordProduct V m C) (hUV : Disjoint U V) :
    IsWordProduct (U ∪ V) (n + m) (B ++ C) := by
  obtain ⟨hBo, hBp, hBu, hBn⟩ := hB
  obtain ⟨hCo, hCp, hCu, hCn⟩ := hC
  refine ⟨?_, List.pairwise_append.mpr ⟨hBp, hCp, ?_⟩, ?_, ?_⟩
  · simpa only [List.mem_append, or_imp, forall_and] using
      fun x => And.intro (hBo x) (hCo x)
  · intro x hx y hy
    refine Finset.disjoint_left.mpr fun i hix hiy => ?_
    exact Finset.disjoint_left.mp hUV ((hBu i).mpr ⟨x, hx, hix⟩) ((hCu i).mpr ⟨y, hy, hiy⟩)
  · intro i
    simp only [Finset.mem_union, hBu i, hCu i, List.mem_append]
    aesop
  · rw [List.map_append, List.sum_append, Finset.card_union_of_disjoint hUV, Nat.cast_add]
    linarith

/-- A product with disjoint photons distributes over the two finite expansions. -/
private theorem isWordSum_mul {U V : Finset Photon} {n m : ℤ} {f g : ℝ → Times → ℂ}
    (hf : IsWordSum U n f) (hg : IsWordSum V m g) (hUV : Disjoint U V) :
    IsWordSum (U ∪ V) (n + m) (fun d t => f d t * g d t) := by
  obtain ⟨l, a, B, hB, hf⟩ := hf
  obtain ⟨k, b, C, hC, hg⟩ := hg
  refine isWordSum_of_fintype (J := Fin l × Fin k) (fun i d => a i.1 d * b i.2 d)
    (fun i => B i.1 ++ C i.2)
    (fun i => ⟨(hB i.1).1.mul (hC i.2).1, isWordProduct_append (hB i.1).2 (hC i.2).2 hUV⟩) ?_
  intro d hd t ht
  rw [hf d hd t ht, hg d hd t ht, ← Complex.ofReal_mul, Fintype.sum_prod_type, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [List.map_append, List.prod_append]
  ring

/-- The bounds add for the product of two series. -/
theorem IsSeriesWordSum.mul {n m : ℤ} {f g : ℝ → Times → Series} (hf : IsSeriesWordSum n f) (hg :
    IsSeriesWordSum m g) :
    IsSeriesWordSum (n + m) fun d t => Series.mul (f d t) (g d t) := by
  intro U
  apply isWordSum_sum U.powerset (fun V d t => f d t V * g d t (U \ V))
  intro V hV
  simpa only [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hV)] using
    isWordSum_mul (hf V) (hg (U \ V)) Finset.disjoint_sdiff

/-- The unit series is the empty product. -/
theorem isSeriesWordSum_one : IsSeriesWordSum 0 fun _ _ => Series.one := by
  intro U
  by_cases hU : U = ∅
  · subst U
    refine isWordSum_of_fintype (J := Fin 1) (fun _ _ => 1) (fun _ => [])
      (fun _ => ⟨isRationalCoefficient_const _, by simp [IsWordProduct]⟩) ?_
    simp [Series.one]
  · simpa [Series.one, hU, Pi.zero_def] using isWordSum_zero U 0

/-- The series zero is the empty sum. -/
theorem isSeriesWordSum_zero (n : ℤ) : IsSeriesWordSum n 0 := fun U => isWordSum_zero U n

/-- The bound can be increased. -/
theorem IsSeriesWordSum.weaken {n m : ℤ} {f : ℝ → Times → Series} (hf : IsSeriesWordSum n f) (hnm :
    n ≤ m) :
    IsSeriesWordSum m f := by
  intro U
  obtain ⟨k, a, B, hB, hf⟩ := hf U
  exact ⟨k, a, B, fun i =>
    ⟨(hB i).1, (hB i).2.1, (hB i).2.2.1, (hB i).2.2.2.1,
      (hB i).2.2.2.2.trans (by linarith)⟩, hf⟩

/-- Interpret a finite sum of series coefficient by coefficient. -/
private theorem isSeriesWordSum_sum {J : Type} {n : ℤ} (s : Finset J)
    (f : J → ℝ → Times → Series) (h : ∀ i ∈ s, IsSeriesWordSum n (f i)) :
    IsSeriesWordSum n (fun d t => ∑ i ∈ s, f i d t) := by
  intro U
  simpa only [Finset.sum_apply] using isWordSum_sum s (fun i d t => f i d t U) (fun i hi =>
      h i hi U)

/-- The exponent multiplies the bound under repeated series multiplication. -/
private theorem isSeriesWordSum_pow {n : ℤ} {f : ℝ → Times → Series}
    (hf : IsSeriesWordSum n f) (k : ℕ) :
    IsSeriesWordSum ((k : ℤ) * n) (fun d t => Series.pow (f d t) k) := by
  induction k with
  | zero => simpa [Series.pow] using isSeriesWordSum_one
  | succ k ih =>
    change IsSeriesWordSum ((↑(k + 1) : ℤ) * n) (fun d t =>
        Series.mul (f d t) (Series.pow (f d t) k))
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact hf.mul ih

/-- A substitution step and its negation preserve the mass bound. -/
private theorem isSeriesWordSum_massStep {p : ℕ → ℝ → Times → Series}
    (hp : ∀ k : ℕ, IsSeriesWordSum ((k : ℤ) - 1) (p k)) {m : ℝ → Times → Series}
    (hm : IsSeriesWordSum (-1) m) : IsSeriesWordSum (-1) (fun d t => -Series.subst (fun k =>
        p k d t) (m d t)) := by
  have hs : IsSeriesWordSum (-1) (fun d t => Series.subst (fun k => p k d t) (m d t)) := by
    apply isSeriesWordSum_sum
    intro k _
    convert (hp k).mul (isSeriesWordSum_pow hm k) using 1
    ring
  exact hs.neg

/-- Erase external vertex, unit, and transfer points. -/
private def photonName : Point 4 → Option Photon
  | .photon i => some i
  | _ => none

/-- Erasing nonphoton points preserves the number of ends of a given photon. -/
private theorem count_filterMap_photonName (v : List (Point 4)) (i : Photon) :
    (v.filterMap photonName).count i = v.count (.photon i) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    cases x <;> simp [photonName, List.filterMap_cons, ih, List.count_cons, beq_iff_eq]

/-- A word whose photon points form an irreducible word contains both ends of a photon or neither.
-/
private theorem count_photon_eq_zero_or_two {U : Finset Photon} {w : List Photon} (hw :
    IsIrreducibleWord U w)
    {v : List (Point 4)} (hr : v.filterMap photonName = w) (i : Photon) :
    v.count (.photon i) = 0 ∨ v.count (.photon i) = 2 := by
  rw [← count_filterMap_photonName, hr]
  by_cases hi : i ∈ U
  · exact Or.inr (hw.2.2.1 i hi)
  · exact Or.inl (List.count_eq_zero_of_not_mem fun h =>
      hi (hw.2.1 ▸ List.mem_toFinset.mpr h))

/-- The sites count a photon name and the letters at the external vertex and transfer points. -/
private theorem countF_flatMap_pointFactors (v : List (Point 4)) (pr ki : Letter ℝ) (q : ℕ) :
    countF q (v.flatMap (pointFactors pr ki)) =
      (if h : 2 ≤ q ∧ q < 6 then v.count (.photon ⟨q - 2, by omega⟩) else 0) +
      v.count .external * countF q [.site pr] + v.count .transfer * countF q [.site ki] := by
  induction v with
  | nil => by_cases hq : 2 ≤ q ∧ q < 6 <;> simp [hq]
  | cons x v ih =>
    rw [List.flatMap_cons, countF_append, ih]
    cases x
    case photon i =>
      have hi : i.val < 4 := i.isLt
      by_cases hq : 2 ≤ q ∧ q < 6
      · have he : i = (⟨q - 2, by omega⟩ : Photon) ↔ 2 + i.val = q := by
          rw [Fin.ext_iff]
          change (i.val = q - 2) ↔ 2 + i.val = q
          omega
        simp [pointFactors, hq, List.count_cons, beq_iff_eq, he]
        omega
      · have he : 2 + i.val ≠ q := by omega
        simp [pointFactors, hq, he]
    all_goals
      by_cases hq : 2 ≤ q ∧ q < 6 <;>
        simp [pointFactors, hq, Nat.add_mul] <;> omega

/-- The outer factors, external vertex letters, and transfer letters use names zero and one at most
twice each. -/
private def IsFrameBound (F : List (Factor ℝ)) : Prop :=
  ∀ q, countF q F ≤ 2 ∧ (2 ≤ q → countF q F = 0)

/-- Repeated letters contribute their count multiplied by their multiplicity. -/
private theorem countF_replicate_site (q : ℕ) (a : Letter ℝ) (k : ℕ) :
    countF q (List.replicate k (.site a)) = k * countF q [.site a] := by
  cases a <;> simp [countF, List.countP_replicate, List.countP_cons]

/-- The photons of an irreducible word have the indices from `2` to `5`, above those of the external
vertex and the transfer point. -/
private theorem hasFreeIndices_of_frame {U : Finset Photon} {w : List Photon} (hw :
    IsIrreducibleWord U w)
    {v : List (Point 4)} (hr : v.filterMap photonName = w) {p k : ℕ}
    (hprobe : v.count .external = p) (hkick : v.count .transfer = k) {F : List (Factor ℝ)}
    {pr ki : Letter ℝ}
    (hframe : IsFrameBound (F ++ (List.replicate p (.site pr) ++ List.replicate k (.site ki)))) :
    HasFreeIndices v F pr ki := by
  intro q
  rw [countF_append, countF_flatMap_pointFactors, hprobe, hkick]
  obtain ⟨hmax, hhigh⟩ := hframe q
  simp only [countF_append, countF_replicate_site] at hmax hhigh
  by_cases hq : 2 ≤ q ∧ q < 6
  · rw [dite_eq_left hq]
    have hz := hhigh hq.1
    have hc := count_photon_eq_zero_or_two hw hr (⟨q - 2, by omega⟩ : Photon)
    omega
  · rw [dite_eq_right hq]
    constructor
    · omega
    · intro hq6
      have hz := hhigh (by omega)
      omega

/-- Inserting a point inside a list preserves both endpoints. -/
private theorem ends_insertIdx {gram : Type} (v : List gram) (x : gram) (p : ℕ)
    (hp : 0 < p) (hv : p < v.length) :
    (v.insertIdx p x).head? = v.head? ∧ (v.insertIdx p x).getLast? = v.getLast? := by
  have h : v.insertIdx p x = v.take p ++ x :: v.drop p := by
    induction v generalizing p with
    | nil => simp at hv
    | cons y v ih =>
      cases p with
      | zero => omega
      | succ p =>
        simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
            List.cons_append]
        congr 1
        cases p with
        | zero => rfl
        | succ p => exact ih _ (by omega) (by simpa using hv)
  rw [h]
  constructor
  · have hn : v.head? ≠ none := by simpa using (List.length_pos_iff.mp (by omega : 0 < v.length))
    cases hh : v.head? with
    | none => exact (hn hh).elim
    | some y => simp [List.head?_take, Nat.ne_of_gt hp, hh]
  · rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons,
      List.getLast?_drop, ite_eq_right (Nat.not_le.mpr hv)]
    have hn : v.getLast? ≠ none := by
      simpa using (List.length_pos_iff.mp (by omega : 0 < v.length))
    cases hh : v.getLast? with
    | none => exact (hn hh).elim
    | some y => rfl

/-- A nonphoton insertion preserves the list obtained by erasing nonphoton points. -/
private theorem filterMap_insertIdx_of_none {gram B : Type} (f : gram → Option B) (v :
    List gram) (x : gram)
    (hx : f x = none) (p : ℕ) : (v.insertIdx p x).filterMap f = v.filterMap f := by
  induction v generalizing p with
  | nil => cases p <;> simp [hx]
  | cons y v ih => cases p <;> simp [List.filterMap_cons, ih, hx]

/-- Marking inserts a external vertex at the specified index. -/
private theorem markedWord_eq_insertIdx (w : List Photon) (p : ℕ) (hp : p ≤ w.length) :
    markedWord w (some p) = (w.map some).insertIdx p none := by
  unfold markedWord
  induction w generalizing p with
  | nil =>
    cases p with
    | zero => rfl
    | succ p => simp at hp
  | cons i w ih =>
    cases p with
    | zero => rfl
    | succ p => simp [← ih p (by simpa using hp)]

/-- With the external vertex inside, the word still begins and ends with a photon. -/
private theorem markedWord_ends {w : List Photon} {p : Option ℕ} (hw : w ≠ []) (hp :
    IsPosition w p) :
    ∃ i j : Photon, (markedWord w p).head? = some (some i) ∧ (markedWord w p).getLast? =
        some (some j) := by
  have hhead : (w.map some).head? = some (some (w.head hw)) := by
    rw [List.head?_map, List.head?_eq_some_head hw]
    rfl
  have hlast : (w.map some).getLast? = some (some (w.getLast hw)) := by
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hw]
    rfl
  refine ⟨w.head hw, w.getLast hw, ?_⟩
  cases p with
  | none => exact ⟨hhead, hlast⟩
  | some p =>
    obtain ⟨hh, hl⟩ := ends_insertIdx (w.map some) none p hp.1 (by simpa using hp.2)
    rw [markedWord_eq_insertIdx w p hp.2.le, hh, hl]
    exact ⟨hhead, hlast⟩

/-- Reading back the photon ends of a marked word gives the original word. -/
private theorem filterMap_markedWord (w : List Photon) (p : Option ℕ) :
    (markedWord w p).filterMap id = w := by
  cases p with
  | none => simp [markedWord, List.filterMap_map]
  | some p => simp [markedWord, -List.map_take, -List.map_drop, List.filterMap_map]

/-- Spreading a word keeps its photon sequence. -/
private theorem filterMap_insertUnits (v : List (Option Photon)) (a : Fin v.length → Fin 5) :
    (insertUnits v a).filterMap photonName = v.filterMap id := by
  have hblock (i : Fin v.length) :
      (Point.ofMark (v.get i) :: List.replicate (a i).val (Point.unit :
          Point 4)).filterMap photonName =
        List.filterMap id [v.get i] := by
    have hr : (List.replicate (a i).val (Point.unit : Point 4)).filterMap photonName = [] := by
      simp [List.filterMap_eq_nil_iff, photonName]
    cases v.get i <;> simp [hr, Point.ofMark, photonName]
  simp only [insertUnits, List.filterMap_flatten, List.map_ofFn]
  rw [show List.filterMap photonName ∘ (fun i =>
      Point.ofMark (v.get i) :: List.replicate (a i).val Point.unit) =
    List.filterMap id ∘ (fun i => [v.get i]) from funext hblock]
  rw [← List.map_ofFn, ← List.filterMap_flatten]
  congr 1
  rw [show (fun i : Fin v.length => [v.get i]) = (fun x => [x]) ∘ v.get from rfl,
    ← List.map_ofFn, List.ofFn_get]
  clear hblock a
  induction v <;> simp [*]

/-- Spreading only changes the count of unit points. -/
private theorem count_insertUnits {v : List (Option Photon)} {a : Fin v.length → Fin 5} {x :
    Point 4}
    (hx : x ≠ .unit) : (insertUnits v a).count x = (v.map Point.ofMark).count x := by
  have hblock (i : Fin v.length) :
      (Point.ofMark (v.get i) :: List.replicate (a i).val Point.unit).count x =
        [Point.ofMark (v.get i)].count x := by
    have hr : (List.replicate (a i).val Point.unit).count x = 0 :=
      List.count_eq_zero_of_not_mem fun hm => hx (List.eq_of_mem_replicate hm)
    simp [List.count_cons, hr]
  have hsingle : (List.ofFn (fun i : Fin v.length => [Point.ofMark (v.get i)])).flatten =
      v.map Point.ofMark := by
    change (List.ofFn ((fun x => [x]) ∘ (Point.ofMark ∘ v.get))).flatten = _
    rw [← List.map_ofFn, ← List.map_ofFn, List.ofFn_get]
    exact List.flatMap_singleton' _
  rw [← hsingle]
  simp only [insertUnits, List.count_flatten, List.map_ofFn]
  exact congrArg (fun l : List ℕ => l.sum) (congrArg List.ofFn (funext hblock))

/-- The marked word has one external vertex when requested, and no transfer point. -/
private theorem count_insertUnits_markedWord (w : List Photon) (p : Option ℕ)
    (a : Fin (markedWord w p).length → Fin 5) :
    let v := insertUnits (markedWord w p) a
    v.count .external = (if p.isSome then 1 else 0) ∧ v.count .transfer = 0 := by
  dsimp only
  rw [count_insertUnits (x := .external) (by decide), count_insertUnits (x :=
      .transfer) (by decide)]
  have hc (l : List Photon) : (l.map Point.photon).count .external = 0 ∧
      (l.map Point.photon).count .transfer = 0 := by
    constructor <;> apply List.count_eq_zero_of_not_mem <;> simp
  cases p with
  | none => simpa [markedWord, List.map_map, Function.comp_def, Point.ofMark] using hc w
  | some p =>
    simp [markedWord, -List.map_take, -List.map_drop, List.map_map, Function.comp_def, Point.ofMark,
        (hc (w.take p)).1,
      (hc (w.take p)).2, (hc (w.drop p)).1, (hc (w.drop p)).2]

/-- Spreading keeps the first point and, with no final insertions, the last point. -/
private theorem insertUnits_ends (v : List (Option Photon)) (a : Fin v.length → Fin 5)
    (ha : ∀ i, i.val + 1 = v.length → a i = 0)
    {i j : Photon} (hi : v.head? = some (some i)) (hj : v.getLast? = some (some j)) :
    (insertUnits v a).head? = some (.photon i) ∧ (insertUnits v a).getLast? = some (.photon j) := by
  have hv : v ≠ [] := by intro h; simp [h] at hi
  let b := fun k : Fin v.length => Point.ofMark (v.get k) :: List.replicate (a k).val Point.unit
  have hb : List.ofFn b ≠ [] := by simp [List.ofFn_eq_nil_iff, List.length_pos_iff.mpr hv |>.ne']
  have hbh : (List.ofFn b).head hb ≠ [] := by rw [List.head_ofFn hb]; simp [b]
  have hbl : (List.ofFn b).getLast hb ≠ [] := by rw [List.getLast_ofFn hb]; simp [b]
  have hne : (List.ofFn b).flatten ≠ [] :=
    List.flatten_ne_nil_iff.mpr ⟨_, List.head_mem hb, hbh⟩
  have hfirst : v.get ⟨0, List.length_pos_iff.mpr hv⟩ = some i := by
    simpa [List.head?_eq_some_head hv, List.head_eq_getElem, List.get_eq_getElem] using hi
  have hlast : v.get ⟨v.length - 1, Nat.sub_one_lt (List.length_pos_iff.mpr hv).ne'⟩ = some j := by
    simpa [List.getLast?_eq_some_getLast hv, List.getLast_eq_getElem, List.get_eq_getElem] using hj
  change (List.ofFn b).flatten.head? = _ ∧ (List.ofFn b).flatten.getLast? = _
  constructor
  · rw [List.head?_eq_some_head hne,
      List.head_flatten_eq_head_head hne hbh]
    have h := congrArg List.head? (List.head_ofFn hb)
    rw [List.head?_eq_some_head hbh] at h
    simpa only [b, List.head?_cons, hfirst, Point.ofMark] using h
  · rw [List.getLast?_eq_some_getLast hne,
      List.getLast_flatten_eq_getLast_getLast hne hbl]
    have hz := ha ⟨v.length - 1, Nat.sub_one_lt (List.length_pos_iff.mpr hv).ne'⟩ (by
      change v.length - 1 + 1 = v.length
      have := List.length_pos_iff.mpr hv
      omega)
    have h := congrArg List.getLast? (List.getLast_ofFn hb)
    rw [List.getLast?_eq_some_getLast hbl] at h
    simpa only [b, hz, Fin.val_zero, List.replicate_zero, hlast, Point.ofMark,
        List.getLast?_singleton] using h

/-- The distribution indices give the total length after spreading. -/
private theorem length_insertUnits {v : List (Option Photon)} {p j k : ℕ} {a : Fin v.length → Fin 5}
    (ha : a ∈ Reference.massOrders v p j k) : (insertUnits v a).length = v.length + j + k := by
  have h := (Finset.mem_filter.mp ha).2
  simp only [insertUnits, List.length_flatten, List.map_ofFn, Function.comp_apply, List.length_cons,
    List.length_replicate, List.sum_ofFn]
  have hsum : (∑ i, (a i).val) = j + k := by
    rw [← h.2.1, ← h.2.2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < p
    · simp [hi, Nat.not_le.mpr hi]
    · simp [hi, Nat.le_of_not_gt hi]
  rw [Finset.sum_add_distrib, hsum]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- An internal prefix of a word with photon endpoints reads as an internal photon prefix. -/
private theorem count_photon_prefix {v : List (Point 4)} {w : List Photon} {i j : Photon}
    (hr : v.filterMap photonName = w) (hi : v.head? = some (.photon i))
    (hj : v.getLast? = some (.photon j)) {r : ℕ} (h0 : 0 < r) (hrv : r < v.length) :
    ∃ q, 0 < q ∧ q < w.length ∧ (v.take r).filterMap photonName = w.take q := by
  let a := (v.take r).filterMap photonName
  let b := (v.drop r).filterMap photonName
  have ha : a ≠ [] := by
    have h := List.head?_eq_some_iff.mp (show (v.take r).head? = some (.photon i) by
      simp [List.head?_take, Nat.ne_of_gt h0, hi])
    obtain ⟨l, hl⟩ := h
    simp [a, hl, photonName]
  have hb : b ≠ [] := by
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp
      (show (v.drop r).getLast? = some (.photon j) by
        simp [List.getLast?_drop, Nat.not_le.mpr hrv, hj])
    simp [b, hl, photonName]
  have hab : a ++ b = w := by
    rw [show a ++ b = ((v.take r ++ v.drop r).filterMap photonName) by
      simp only [a, b, List.filterMap_append], List.take_append_drop, hr]
  refine ⟨a.length, List.length_pos_iff.mpr ha, ?_, ?_⟩
  · rw [← hab, List.length_append]
    have := List.length_pos_iff.mpr hb
    omega
  · exact List.prefix_iff_eq_take.mp ⟨b, hab⟩

/-- An irreducible word with photons at both ends is a product with one factor. -/
private theorem isWordProduct_singleton {U : Finset Photon} {w : List Photon} (hw :
    IsIrreducibleWord U w) {x : Piece}
    (hr : x.v.filterMap photonName = w)
    (he : ∃ i j : Photon, x.v.head? = some (.photon i) ∧ x.v.getLast? = some (.photon j))
    {n : ℤ} (hg : (lineCount x.v : ℤ) ≤ 2 * U.card + n)
    (hname : HasFreeIndices x.v x.F x.pr x.ki) : IsWordProduct U n [x] := by
  obtain ⟨i, j, hi, hj⟩ := he
  have hn : x.v ≠ [] := by intro h; simp [h] at hi
  have hcount (k : Photon) : x.v.count (.photon k) = w.count k :=
      by rw [← count_filterMap_photonName, hr]
  refine ⟨?_, by simp, ?_, by simpa using hg⟩
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨hn, count_photon_eq_zero_or_two hw hr, ?_, hname⟩
    intro e hgap
    obtain ⟨q, hq0, hq, hread⟩ := count_photon_prefix hr hi hj (r := e + 1) (by omega)
      (by unfold lineCount at hgap; omega)
    obtain ⟨k, _, hk⟩ := hw.2.2.2 q hq0 hq
    exact ⟨k, by simp [photonsOver, ← count_filterMap_photonName, hread, hk]⟩
  · intro k
    rw [← hw.2.1]
    simp only [List.mem_toFinset, List.mem_singleton, exists_eq_left, Piece.photons,
        Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [← List.count_pos_iff, ← List.count_pos_iff, hcount]

/-- The external vertex adds one point to the word. -/
private theorem length_markedWord_add (w : List Photon) (p : Option ℕ) (hp : IsPosition w p) :
    (markedWord w p).length = w.length + (if p.isSome then 1 else 0) := by
  cases p with
  | none => simp [markedWord]
  | some q =>
    rw [markedWord_eq_insertIdx w q hp.2.le,
        List.length_insertIdx_of_le_length (by simpa using hp.2.le)]
    simp

/-- The spread word retains its photon endpoints and has the required line count. -/
private theorem insertUnits_geometry {U : Finset Photon} {w : List Photon} (hw :
    IsIrreducibleWord U w)
    (hlen : w.length = 2 * U.card) {p : Option ℕ} (hp : IsPosition w p)
    {q j k : ℕ} {a : Fin (markedWord w p).length → Fin 5}
    (ha : a ∈ Reference.massOrders (markedWord w p) q j k) :
    let v := insertUnits (markedWord w p) a
    v.filterMap photonName = w ∧
      (∃ i j : Photon, v.head? = some (.photon i) ∧ v.getLast? = some (.photon j)) ∧
      (lineCount v : ℤ) = 2 * U.card + ((j : ℤ) + k + if p.isSome then 0 else -1) := by
  have hc := Finset.card_pos.mpr hw.1
  have hw0 : w ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨i, l, hi, hl⟩ := markedWord_ends hw0 hp
  refine ⟨(filterMap_insertUnits _ _).trans (filterMap_markedWord w p), ⟨i, l,
    insertUnits_ends _ _ (Finset.mem_filter.mp ha).2.1 hi hl⟩, ?_⟩
  unfold lineCount
  rw [length_insertUnits ha, length_markedWord_add w p hp, hlen]
  cases p <;> simp <;> omega

/-- A real reading carries one time factor for each photon. -/
private def IsWeightedWordSum (U : Finset Photon) (n : ℤ) (f : ℝ → Times → ℝ) : Prop :=
  IsWordSum U n (fun d t => ((∏ i ∈ U, t i) * f d t : ℝ))

/-- Addition distributes over the common photon time factor. -/
private theorem isWeightedWordSum_add {U : Finset Photon} {n : ℤ} {f g : ℝ → Times → ℝ}
    (hf : IsWeightedWordSum U n f) (hg : IsWeightedWordSum U n g) :
    IsWeightedWordSum U n (fun d t => f d t + g d t) := by
  simpa only [IsWeightedWordSum, Pi.add_def, mul_add, Complex.ofReal_add] using isWordSum_add hf hg

/-- Subtraction distributes over the common photon time factor. -/
private theorem isWeightedWordSum_sub {U : Finset Photon} {n : ℤ} {f g : ℝ → Times → ℝ}
    (hf : IsWeightedWordSum U n f) (hg : IsWeightedWordSum U n g) :
    IsWeightedWordSum U n (fun d t => f d t - g d t) := by
  have hn : IsWeightedWordSum U n (fun d t => -g d t) := by
    simpa only [IsWeightedWordSum, mul_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_mul,
        one_mul]
      using isWordSum_scale hg (a := fun _ => -1) (isRationalCoefficient_const _)
  simpa only [sub_eq_add_neg] using isWeightedWordSum_add hf hn

/-- A scalar depending on dimension passes through the photon time factor. -/
private theorem isWeightedWordSum_scale {U : Finset Photon} {n : ℤ} {f : ℝ → Times → ℝ}
    (hf : IsWeightedWordSum U n f) {a : ℝ → ℝ} (ha : IsRationalCoefficient a) :
    IsWeightedWordSum U n (fun d t => a d * f d t) := by
  simpa only [IsWeightedWordSum, ← Complex.ofReal_mul, mul_left_comm] using isWordSum_scale hf ha

/-- Distribute the common photon time factor over a finite sum of readings. -/
private theorem isWeightedWordSum_sum {J : Type} {U : Finset Photon} {n : ℤ} (s : Finset J)
    (f : J → ℝ → Times → ℝ) (h : ∀ i ∈ s, IsWeightedWordSum U n (f i)) :
    IsWeightedWordSum U n (fun d t => ∑ i ∈ s, f i d t) := by
  simpa only [IsWeightedWordSum, Finset.mul_sum, Complex.ofReal_sum] using
    isWordSum_sum s (fun j d t => ((∏ i ∈ U, t i) * f j d t : ℝ)) h

/-- Bundling a word into a piece gives its photon-weighted amplitude. -/
private theorem isWeightedWordSum_wordIntegral {U : Finset Photon} {w : List Photon} (hw :
    IsIrreducibleWord U w) {v : List (Point 4)}
    (hr : v.filterMap photonName = w)
    (he : ∃ i j : Photon, v.head? = some (.photon i) ∧ v.getLast? = some (.photon j))
    {n : ℤ} (hg : (lineCount v : ℤ) ≤ 2 * U.card + n) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (hname : HasFreeIndices v F pr ki) :
    IsWeightedWordSum U n (fun d t => wordIntegral v d t 1 F pr ki) := by
  let x : Piece := ⟨v, F, pr, ki⟩
  have hx : IsWordProduct U n [x] := isWordProduct_singleton hw hr he hg hname
  have hph : x.photons = U := Finset.ext fun i => by simpa using (hx.2.2.1 i).symm
  refine isWordSum_of_fintype (J := Fin 1) (fun _ _ => 1) (fun _ => [x])
    (fun _ => ⟨isRationalCoefficient_const _, hx⟩) ?_
  intro d _ t _
  simp [Piece.value, hph, x]

/-- Each self-energy summand has one piece at bound `j - 1`. -/
private theorem isWordSum_selfEnergy {U : Finset Photon} {w : List Photon} (hw :
    IsIrreducibleWord U w)
    (hlen : w.length = 2 * U.card) (j : ℕ) :
    IsWordSum U ((j : ℤ) - 1) (fun d t => wickWords.selfEnergy d t w j) := by
  have h : IsWeightedWordSum U ((j : ℤ) - 1) (fun d t =>
      ∑ a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0,
        massReading (insertUnits (markedWord w none) a) d t 1) := by
    apply isWeightedWordSum_sum
    intro a ha
    obtain ⟨hr, he, hg⟩ := insertUnits_geometry hw hlen (p := none) trivial ha
    obtain ⟨hprobe, hkick⟩ := count_insertUnits_markedWord w none a
    have hb : (lineCount (insertUnits (markedWord w none) a) : ℤ) ≤ 2 * U.card + ((j : ℤ) - 1) := by
      simpa [sub_eq_add_neg] using hg.le
    have hname :
        HasFreeIndices (insertUnits (markedWord w none) a) [restFactor] (.idx 0) (.idx 1) :=
      hasFreeIndices_of_frame (p := 0) hw hr hprobe hkick (by intro q; simp [restFactor])
    simpa only [massReading, div_eq_inv_mul] using
      isWeightedWordSum_scale (isWeightedWordSum_wordIntegral hw hr he hb [restFactor] (.idx 0)
          (.idx 1) hname)
        (a := fun _ => (4 : ℝ)⁻¹) (isRationalCoefficient_const _)
  simpa only [IsWeightedWordSum, WordValues.selfEnergy, wickWords, hw.2.1] using h

/-- **The self-energies** at order `j` in the mass shift have the bound `j - 1`. -/
theorem isSeriesWordSum_bareSelfEnergy (c : Sides) (a : Side) (j : ℕ) :
    IsSeriesWordSum (j - 1) fun d t => bareSelfEnergy wickWords d t c a j := by
  intro U
  by_cases hc : ∀ i ∈ U, c i = a
  · simp only [bareSelfEnergy, ite_eq_left hc]
    apply isWordSum_sum
    intro w hw
    exact isWordSum_selfEnergy (Finset.mem_filter.mp hw).2 (by simp) j
  · simpa only [bareSelfEnergy, ite_eq_right hc, Pi.zero_def] using isWordSum_zero U ((j : ℤ) - 1)

/-- The zeroth order Pauli term is built from amplitudes of the same word. -/
private theorem isWeightedWordSum_pauliRest {U : Finset Photon} {n : ℤ} {v : List (Point 4)}
    (h : ∀ F pr ki, IsFrameBound (F ++ [.site pr]) →
      IsWeightedWordSum U n (fun d t => wordIntegral v d t 1 F pr ki)) :
    IsWeightedWordSum U n (pauliRest v) := by
  have hs (a : Letter ℝ) (ha : a = .idx 1 ∨ a = .vec 1) := isWeightedWordSum_add
    (isWeightedWordSum_sub (isWeightedWordSum_sub (h [restFactor, externalFactor, .site a,
        .site a] (.idx 0) a ?first)
      (h [restFactor, .site a, externalFactor, .site a] (.idx 0) a ?second))
      (h [.site a, externalFactor, .site a, restFactor] (.idx 0) a ?third))
    (h [.site a, .site a, externalFactor, restFactor] (.idx 0) a ?fourth)
  case first | second | third | fourth =>
    rcases ha with rfl | rfl <;> intro q <;> simp [restFactor,
        externalFactor] <;> split_ifs <;> omega
  have hs' (a : Letter ℝ) (ha : a = .idx 1 ∨ a = .vec 1) :=
    isWeightedWordSum_scale (hs a ha) (a := fun _ => (2 : ℝ)⁻¹) (isRationalCoefficient_const _)
  have hframe : IsFrameBound ([restFactor, externalFactor, restFactor] ++ [.site (.idx 0)]) := by
    intro q
    simp [restFactor, externalFactor]
    split_ifs <;> omega
  unfold pauliRest spatialSum
  simpa only [div_eq_inv_mul] using isWeightedWordSum_add
    (isWeightedWordSum_add (hs' (.idx 1) (.inl rfl)) (hs' (.vec 1) (.inr rfl)))
    (isWeightedWordSum_scale (h [restFactor, externalFactor,
        restFactor] (.idx 0) (.idx 1) hframe) (a := fun d => (d - 1) ^ 2)
      ⟨0, (Polynomial.X - 1) ^ 2, by simp⟩)

/-- The transfer term is a sum of amplitude differences for the inserted word. -/
private theorem isWeightedWordSum_pauliTransfer {U : Finset Photon} {n : ℤ} {v : List (Point 4)}
    (h : ∀ F pr ki, IsFrameBound (F ++ [.site pr, .site ki]) →
      IsWeightedWordSum U n (fun d t => wordIntegral v d t 1 F pr ki)) :
    IsWeightedWordSum U n (pauliTransfer v) := by
  have hs (a : Letter ℝ) (ha : a = .idx 1 ∨ a = .vec 1) :=
    isWeightedWordSum_sub (h [restFactor, .site a, externalFactor, restFactor] (.idx 0) a ?first)
      (h [restFactor, externalFactor, .site a, restFactor] (.idx 0) a ?second)
  case first | second =>
    rcases ha with rfl | rfl <;> intro q <;> simp [restFactor,
        externalFactor] <;> split_ifs <;> omega
  exact isWeightedWordSum_add (hs (.idx 1) (.inl rfl)) (hs (.vec 1) (.inr rfl))

/-- The denominator of the projection to the magnetic moment gives a rational coefficient. -/
private theorem isRationalCoefficient_pauliScale :
    IsRationalCoefficient fun d => (8 * (d - 1) * (d - 2))⁻¹ := by
  refine ⟨1, Polynomial.C 8⁻¹, fun d hd => ?_⟩
  have h1 : d - 1 ≠ 0 := by linarith
  have h2 : d - 2 ≠ 0 := by linarith
  rw [Polynomial.eval_C]
  field_simp

/-- Inserting the transfer point inside the word adds just one line. -/
private theorem lineCount_insertIdx {v : List (Point 4)} {g : ℕ} (hg : g < lineCount v) :
    (lineCount (v.insertIdx (g + 1) .transfer) : ℤ) = (lineCount v : ℤ) + 1 := by
  have h : g + 1 < v.length := by unfold lineCount at hg; omega
  unfold lineCount
  rw [List.length_insertIdx_of_le_length h.le]
  omega

/-- The Pauli reading has at most one more line than the original word. -/
private theorem isWeightedWordSum_pauliReading {U : Finset Photon} {w : List Photon} (hw :
    IsIrreducibleWord U w) {v : List (Point 4)}
    (hr : v.filterMap photonName = w)
    (he : ∃ i j : Photon, v.head? = some (.photon i) ∧ v.getLast? = some (.photon j))
    (hprobe : v.count .external = 1) (hkick : v.count .transfer = 0)
    {n : ℤ} (hn : (lineCount v : ℤ) ≤ 2 * U.card + n) :
    IsWeightedWordSum U (n + 1) (pauliReading v) := by
  have hrest : IsWeightedWordSum U (n + 1) (pauliRest v) :=
    isWeightedWordSum_pauliRest fun F pr ki hframe =>
      isWeightedWordSum_wordIntegral hw hr he (by linarith) F pr ki (hasFreeIndices_of_frame hw hr
          hprobe hkick hframe)
  have hkick (g : ℕ) (hg : g ∈ Finset.range (lineCount v)) :
      IsWeightedWordSum U (n + 1) (fun d t =>
        (if Point.external ∈ v.take (g + 1) then 1 / 2 else -1 / 2) *
          pauliTransfer (v.insertIdx (g + 1) .transfer) d t) := by
    have hgap := Finset.mem_range.mp hg
    have hpos : g + 1 < v.length := by unfold lineCount at hgap; omega
    have hInside := ends_insertIdx v Point.transfer (g + 1) (by omega) hpos
    have hperm := List.perm_insertIdx Point.transfer v hpos.le
    have hprobe' : (v.insertIdx (g + 1) .transfer).count .external = 1 := by
      rw [hperm.count_eq Point.external]
      simp [hprobe]
    have hkick' : (v.insertIdx (g + 1) .transfer).count .transfer = 1 := by
      rw [hperm.count_eq Point.transfer]
      simp [hkick]
    have hr' := (filterMap_insertIdx_of_none photonName v Point.transfer rfl (g + 1)).trans hr
    have hbound : (lineCount (v.insertIdx (g + 1) .transfer) : ℤ) ≤ 2 * U.card + (n + 1) := by
      rw [lineCount_insertIdx hgap]
      linarith
    obtain ⟨i, j, hi, hj⟩ := he
    refine isWeightedWordSum_scale (isWeightedWordSum_pauliTransfer fun F pr ki hframe =>
        ?_) (isRationalCoefficient_const _)
    exact isWeightedWordSum_wordIntegral hw hr' ⟨i, j, hInside.1.trans hi,
        hInside.2.trans hj⟩ hbound F pr ki
      (hasFreeIndices_of_frame hw hr' hprobe' hkick' hframe)
  convert isWeightedWordSum_scale (isWeightedWordSum_add hrest (isWeightedWordSum_sum _ _ hkick))
      isRationalCoefficient_pauliScale using 1
  funext d t
  simp only [pauliReading, div_eq_inv_mul]

/-- The charge reading uses the original word with a constant scalar. -/
private theorem isWeightedWordSum_chargeReading {U : Finset Photon} {w : List Photon} (hw :
    IsIrreducibleWord U w) {v : List (Point 4)}
    (hr : v.filterMap photonName = w)
    (he : ∃ i j : Photon, v.head? = some (.photon i) ∧ v.getLast? = some (.photon j))
    (hprobe : v.count .external = 1) (hkick : v.count .transfer = 0)
    {n : ℤ} (hn : (lineCount v : ℤ) ≤ 2 * U.card + n) :
    IsWeightedWordSum U n (chargeReading v) := by
  have hname : HasFreeIndices v [restFactor] (.vec 1) (.idx 1) :=
    hasFreeIndices_of_frame hw hr hprobe hkick (by intro q; simp [restFactor])
  convert isWeightedWordSum_scale (isWeightedWordSum_wordIntegral hw hr he hn [restFactor] (.vec 1)
      (.idx 1) hname)
    (a := fun _ => -(4 : ℝ)⁻¹) (isRationalCoefficient_const _) using 1
  funext d t
  simp only [chargeReading, div_eq_inv_mul, mul_neg, neg_mul]

/-- Each vertex summand has the charge or Pauli line bound. -/
private theorem isWordSum_vertex {U : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord U w)
    (hlen : w.length = 2 * U.card) {p : ℕ} (hlegal : IsPosition w (some p))
    (mag : Bool) (j k : ℕ) :
    IsWordSum U ((j : ℤ) + k + if mag then 1 else 0) (fun d t =>
        wickWords.vertex mag d t w p j k) := by
  have h : IsWeightedWordSum U ((j : ℤ) + k + if mag then 1 else 0) (fun d t =>
      ∑ a ∈ Reference.massOrders (markedWord w (some p)) p j k,
        if mag then pauliReading (insertUnits (markedWord w (some p)) a) d t else chargeReading
            (insertUnits (markedWord w (some p)) a) d t) := by
    apply isWeightedWordSum_sum
    intro a ha
    obtain ⟨hr, he, hg⟩ := insertUnits_geometry hw hlen hlegal ha
    obtain ⟨hprobe, hkick⟩ := count_insertUnits_markedWord w (some p) a
    have hb : (lineCount (insertUnits (markedWord w (some p)) a) : ℤ) ≤ 2 * U.card + ((j : ℤ) +
        k) := by
      simpa using hg.le
    cases mag
    · simpa using isWeightedWordSum_chargeReading hw hr he hprobe hkick hb
    · exact isWeightedWordSum_pauliReading hw hr he hprobe hkick hb
  simpa only [IsWeightedWordSum, wickWords, hw.2.1] using h

/-- **The vertices** at orders `j` and `k` in the mass shifts have the bound `j + k`, and one more
for the magnetic moment. -/
theorem isSeriesWordSum_bareVertex (mag : Bool) (c : Sides) (j k : ℕ) :
    IsSeriesWordSum (j + k + if mag then 1 else 0) fun d t => bareVertex wickWords mag d t c j k :=
        by
  intro U
  unfold bareVertex
  apply isWordSum_sum
  intro w hw
  apply isWordSum_sum
  intro p hpos
  obtain ⟨hp0, hp⟩ := Finset.mem_Ico.mp hpos
  by_cases hc : ∀ i ∈ U, c i = sidesAt (List.ofFn w) p i
  · simp only [ite_eq_left hc]
    exact isWordSum_vertex (Finset.mem_filter.mp hw).2 (by simp) ⟨hp0, by simpa using hp⟩ mag j k
  · simpa only [ite_eq_right hc, Pi.zero_def] using isWordSum_zero U ((j : ℤ) + k +
      if mag then 1 else 0)

/-- **The mass shift**: its word products have at least one line less than twice the number of
photons. -/
theorem isSeriesWordSum_massShift (c : Sides) (a : Side) : IsSeriesWordSum (-1) fun d t =>
    massShift wickWords d t c a := by
  let hs := fun {m : ℝ → Times → Series} (hm : IsSeriesWordSum (-1) m) =>
    isSeriesWordSum_massStep (fun k => isSeriesWordSum_bareSelfEnergy c a k) hm
  exact hs (hs (hs (hs (isSeriesWordSum_zero (-1)))))

/-- Each summand of the vertex: the powers of the mass shift make up for the lines of the unit
points. -/
private theorem isSeriesWordSum_vertexTerm (mag : Bool) (c : Sides) (j k : ℕ) :
    IsSeriesWordSum (if mag then 1 else 0) (fun d t =>
      Series.mul (bareVertex wickWords mag d t c j k)
        (Series.mul (Series.pow (massShift wickWords d t c Side.before) j) (Series.pow (massShift
            wickWords d t c Side.after) k))) := by
  convert (isSeriesWordSum_bareVertex mag c j k).mul
    ((isSeriesWordSum_pow (isSeriesWordSum_massShift c Side.before) j).mul (isSeriesWordSum_pow
        (isSeriesWordSum_massShift c Side.after) k)) using 1
  ring

/-- **The vertex with the mass shifts** has the bound `1` for the magnetic moment and `0` for the
charge. -/
theorem isSeriesWordSum_vertexSeries (mag : Bool) (c : Sides) :
    IsSeriesWordSum (if mag then 1 else 0) fun d t => vertexSeries wickWords mag d t c := by
  have hs : IsSeriesWordSum (if mag then 1 else 0) (fun d t : _ => if mag then (0 :
      Series) else Series.one) := by
    cases mag
    · exact isSeriesWordSum_one
    · exact isSeriesWordSum_zero 1
  change IsSeriesWordSum (if mag then 1 else 0) (_ + _)
  exact hs.add (isSeriesWordSum_sum _ _ fun j _ => isSeriesWordSum_sum _ _ fun k _ =>
      isSeriesWordSum_vertexTerm mag c j k)

/-- The inverse of a series with bound `0` has bound `0`. -/
private theorem isSeriesWordSum_inv {f : ℝ → Times → Series}
    (hf : IsSeriesWordSum 0 f) : IsSeriesWordSum 0 (fun d t => Series.inv (f d t)) := by
  have hs : IsSeriesWordSum 0 ((fun _ _ => Series.one) + -f) := isSeriesWordSum_one.add hf.neg
  unfold Series.inv
  apply isSeriesWordSum_sum
  intro k _
  simpa only [mul_zero, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using isSeriesWordSum_pow hs k

/-- **The renormalized moment is a finite sum of products of words** with at most nine lines
together. -/
theorem isWordSum_renormalizedMoment (c : Sides) :
    IsWordSum Finset.univ 1 fun d t => renormalizedMoment wickWords d t c Finset.univ :=
  ((isSeriesWordSum_vertexSeries true c).mul (isSeriesWordSum_inv (isSeriesWordSum_vertexSeries
      false c))) Finset.univ

end

end QED.FourLoop.GroupV.Word

end
