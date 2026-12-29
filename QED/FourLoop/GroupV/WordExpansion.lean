/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordMatrices

/-!
# The reference as a sum over words with unit points

`electronLine_eq_sum_words`: the electron line of the reference with mass insertions is the sum over
the words with unit points, and its derivative in the momentum transfer is the sum over the places
of the transfer point. This is algebra at fixed momenta.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF)
open QED.FourLoop.ProperTime (pairings gaussianExponent integral_exp_neg_sum
  integral_gaussian_multilinear)
open QED.FourLoop.GroupV.Reference (ComplexMomentum PhotonMomenta shifted photonWeight)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section



/-- The original letter carried by a point. Unit and transfer points carry no letter. -/
private def pointLetters : Point 4 → List (Option Photon)
  | .photon i => [some i]
  | .external => [none]
  | .unit | .transfer => []

/-- The letters seen after reading the first `n` points. -/
private def prefixLetters (u : List (Option Photon)) (v : List (Point 4)) (n : ℕ) :
    List (Option Photon) :=
  u ++ (v.take n).flatMap pointLetters

/-- Reading the first point updates the prefix for the rest of the word. -/
private theorem prefixLetters_cons (u : List (Option Photon)) (p : Point 4) (v :
    List (Point 4)) (n : ℕ) :
    prefixLetters u (p :: v) (n + 1) =
      prefixLetters (u ++ pointLetters p) v n := by
  simp [prefixLetters, List.append_assoc]

/-- The ordered product, with each line evaluated on its preceding letters. -/
private def evaluate {R : Type*} [Monoid R] (S : List (Option Photon) → R) (G : Point 4 → R)
    (u : List (Option Photon)) : List (Point 4) → R
  | [] => 1
  | p :: v =>
    let u' := u ++ pointLetters p
    evaluate S G u' v * ((if v.isEmpty then 1 else S u') * G p)

/-- The empty tail contributes no line. -/
private theorem evaluate_singleton {R : Type*} [Monoid R] (S : List (Option Photon) → R)
    (G : Point 4 → R) (u : List (Option Photon)) (p : Point 4) :
    evaluate S G u [p] = G p := by
  simp [evaluate]

/-- The recursive and indexed ordered products agree. -/
private theorem evaluate_eq_product {R : Type*} [Monoid R] (S : List (Option Photon) → R)
    (G : Point 4 → R) (u : List (Option Photon)) (v : List (Point 4)) :
    evaluate S G u v =
      (List.ofFn fun i : Fin v.length =>
        (if i.val < lineCount v then S (prefixLetters u v (i.val + 1)) else 1) *
          G (v.get i)).reverse.prod := by
  induction v generalizing u with
  | nil => simp [evaluate]
  | cons p v ih =>
    rw [evaluate, ih]
    simp only [List.length_cons, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_singleton, List.get_cons_zero, Fin.val_zero, Fin.val_succ]
    congr 1
    · apply congrArg (fun f : Fin v.length → R => (List.ofFn f).reverse.prod)
      funext i
      have hi : i.val + 1 < lineCount (p :: v) ↔ i.val < lineCount v := by
        simp only [lineCount, List.length_cons]
        omega
      simp only [hi, prefixLetters_cons, List.get_cons_succ']
    · cases v <;> simp [lineCount, prefixLetters]

/-- A propagator whose second component inserts one transfer vertex. -/
private def lineJet (S : List (Option Photon) → SeSpinMatrix) (c : List (Option Photon) → ℂ) (B :
    SeSpinMatrix)
    (u : List (Option Photon)) : SeCtDual :=
  ⟨S u, c u • (S u * B * S u)⟩

/-- Forgetting the derivative leaves the ordered product of value components. -/
private theorem evaluate_fst (S : List (Option Photon) → SeCtDual) (G : Point 4 → SeSpinMatrix)
    (u : List (Option Photon)) (v : List (Point 4)) :
    (evaluate S (fun p => TrivSqZeroExt.inl (G p)) u v).fst =
      evaluate (fun t => (S t).fst) G u v := by
  induction v generalizing u with
  | nil => simp [evaluate]
  | cons p v ih =>
    rw [evaluate, evaluate, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, ih,
      TrivSqZeroExt.fst_inl]
    cases v <;> simp

/-- The derivative is the sum of ordered products with one transfer point inserted. -/
private theorem evaluate_snd (S : List (Option Photon) → SeSpinMatrix) (c : List (Option Photon) →
    ℂ)
    (B : SeSpinMatrix) (G : Point 4 → SeSpinMatrix) (hG : G .transfer = B)
    (u : List (Option Photon)) (v : List (Point 4)) :
    (evaluate (lineJet S c B) (fun p => TrivSqZeroExt.inl (G p)) u v).snd =
      ∑ g ∈ Finset.range (lineCount v), c (prefixLetters u v (g + 1)) •
        evaluate S G u (v.insertIdx (g + 1) .transfer) := by
  induction v generalizing u with
  | nil => simp [evaluate, lineCount]
  | cons p v ih =>
    by_cases hv : v = []
    · subst v
      simp [evaluate_singleton, lineCount]
    · have hne : v.isEmpty = false := List.isEmpty_eq_false_iff.mpr hv
      let u' := u ++ pointLetters p
      have hgap : lineCount (p :: v) = lineCount v + 1 := by
        have hlen : v.length ≠ 0 := by simpa using hv
        simp only [lineCount, List.length_cons]
        omega
      have htail (n : ℕ) :
          (v.insertIdx n .transfer).isEmpty = false := by
        cases v with
        | nil => exact (hv rfl).elim
        | cons q qs => cases n <;> rfl
      have hinsert (g : ℕ) :
          evaluate S G u (p :: v.insertIdx (g + 1) .transfer) =
            evaluate S G u' (v.insertIdx (g + 1) .transfer) * (S u' * G p) := by
        rw [evaluate, htail]
        rfl
      have hfirst :
          evaluate S G u ((p :: v).insertIdx (0 + 1) .transfer) =
            evaluate S G u' v * (S u' * B) * (S u' * G p) := by
        rw [List.insertIdx_succ_cons, List.insertIdx_zero]
        simp only [evaluate, hG, hne, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          pointLetters, List.append_nil, u']
      have hfst : (lineJet S c B u' * (TrivSqZeroExt.inl (G p) : SeCtDual)).fst =
          S u' * G p := rfl
      have hsnd : (lineJet S c B u' * (TrivSqZeroExt.inl (G p) : SeCtDual)).snd =
          (c u' • (S u' * B * S u')) * G p := by
        change S u' * 0 + (c u' • (S u' * B * S u')) * G p = _
        rw [mul_zero, zero_add]
      rw [hgap, Finset.sum_range_succ', evaluate, hne]
      change ((evaluate (lineJet S c B) (fun t => TrivSqZeroExt.inl (G t)) u' v) *
        (lineJet S c B u' * TrivSqZeroExt.inl (G p))).snd = _
      rw [DualNumber.snd_mul, hfst, hsnd, evaluate_fst, ih u', Finset.sum_mul, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun g _ => ?_
        rw [prefixLetters_cons, List.insertIdx_succ_cons, hinsert, Matrix.smul_mul]
      · rw [prefixLetters_cons, hfirst]
        simp only [lineJet, TrivSqZeroExt.fst_mk, prefixLetters, List.take_zero,
          List.flatMap_nil, List.append_nil, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, u']

/-! ### Unit points -/

/-- Adding a point for a letter and then reading it recovers the letter. -/
private theorem pointLetters_point (p : Option Photon) : pointLetters (Point.ofMark p) = [p] := by
  cases p <;> rfl

/-- The first block of a spread word starts with its first point. -/
private theorem spread_cons (p : Option Photon) (v : List (Option Photon))
    (a : Fin (p :: v).length → Fin 5) :
    insertUnits (p :: v) a =
      Point.ofMark p :: (List.replicate (a 0).val .unit ++ insertUnits v (fun i => a i.succ)) := by
  simp only [insertUnits, List.length_cons, List.ofFn_succ, List.get_cons_zero,
    List.flatten_cons, List.cons_append]
  rfl

/-- Each unit point before a nonempty suffix contributes one identical line. -/
private theorem evaluate_units {R : Type*} [Monoid R] (S : List (Option Photon) → R) (G : Point 4 →
    R)
    (hG : G .unit = 1) (u : List (Option Photon)) (n : ℕ) (v : List (Point 4)) (hv : v ≠ []) :
    evaluate S G u (List.replicate n .unit ++ v) = evaluate S G u v * S u ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (List.replicate n Point.unit ++ v).isEmpty = false := by
      cases n <;> simp [List.replicate_succ, List.isEmpty_eq_false_iff.mpr hv]
    simp only [List.replicate_succ, List.cons_append, evaluate, hn, Bool.false_eq_true,
      ite_false, pointLetters, List.append_nil, hG, mul_one, ih, pow_succ, mul_assoc]

/-- Expanding a power into unit points preserves the ordered product. -/
private theorem evaluate_spread {R : Type*} [Monoid R] (S : List (Option Photon) → R) (G : Point 4 →
    R)
    (hG : G .unit = 1) (u v : List (Option Photon)) (a : Fin v.length → Fin 5)
    (hlast : ∀ i, i.val + 1 = v.length → a i = 0) :
    evaluate S G u (insertUnits v a) =
      (List.ofFn fun i : Fin v.length =>
        if i.val + 1 = v.length then G (Point.ofMark (v.get i))
        else S (u ++ v.take (i.val + 1)) ^ ((a i).val + 1) *
            G (Point.ofMark (v.get i))).reverse.prod := by
  induction v generalizing u with
  | nil => simp [insertUnits, evaluate]
  | cons p v ih =>
    by_cases hv : v = []
    · subst v
      have hzero : a 0 = 0 := hlast 0 rfl
      simp [hzero, insertUnits, evaluate_singleton, List.ofFn_succ]
    · let a' : Fin v.length → Fin 5 := fun i => a i.succ
      let u' := u ++ [p]
      have hlast' (i : Fin v.length) (hi : i.val + 1 = v.length) : a' i = 0 :=
        hlast i.succ (congrArg (· + 1) hi)
      have hspread : insertUnits v a' ≠ [] := by
        cases v with
        | nil => exact (hv rfl).elim
        | cons q qs => simp [spread_cons]
      have hne : (List.replicate (a 0).val Point.unit ++ insertUnits v a').isEmpty = false := by
        exact List.isEmpty_eq_false_iff.mpr fun h => hspread (List.append_eq_nil_iff.mp h).2
      have hhead : ¬ (0 : ℕ) + 1 = v.length + 1 := by simpa using hv
      rw [spread_cons, evaluate, pointLetters_point, hne]
      simp only [Bool.false_eq_true, ite_false]
      rw [evaluate_units S G hG _ _ _ hspread, ih u' a' hlast']
      simp only [List.length_cons, List.ofFn_succ, List.reverse_cons, List.prod_append,
        List.prod_singleton, Fin.val_zero, Fin.val_succ, List.get_cons_zero, hhead, ite_false,
        pow_succ, mul_assoc]
      congr 1
      · apply congrArg (fun f : Fin v.length → R => (List.ofFn f).reverse.prod)
        funext i
        simp only [Nat.add_right_cancel_iff, List.take_succ_cons, List.get_cons_succ',
          List.cons_append, List.append_assoc, List.nil_append, u', a']

/-! ### Momenta and vertices -/

/-- Reading the letters preserves the count of each photon. -/
private theorem count_ph_letters (v : List (Point 4)) (i : Photon) :
    (v.flatMap pointLetters).count (some i) = v.count (.photon i) := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    cases p <;> simp [pointLetters, ih, List.count_cons, beq_iff_eq]

/-- The external vertex appears in a prefix exactly when its letter does. -/
private theorem probe_mem_prefix (v : List (Point 4)) (n : ℕ) :
    none ∈ prefixLetters [] v n ↔ Point.external ∈ v.take n := by
  simp only [prefixLetters, List.nil_append, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, h⟩
    cases p <;> simp_all [pointLetters]
  · exact fun h => ⟨.external, h, by simp [pointLetters]⟩

/-- The line momentum computed from the letters above it. -/
private def letterMomentum (w : List Photon) (z : ℝ) (x : PhotonMomenta w) (u :
    List (Option Photon)) : ComplexMomentum :=
  (Pi.single (0 : Fin 4) (z : ℂ) : ComplexMomentum) -
    ∑ l : ↥w.toFinset, if u.count (some l.val) = 1 then shifted (x l) else 0

/-- Counting open photons in either representation gives the same momentum. -/
private theorem letterMomentum_eq_moms (w : List Photon) (z : ℝ) (x : PhotonMomenta w)
    (v : List (Point 4)) (e : ℕ) :
    letterMomentum w z x (prefixLetters [] v (e + 1)) = lineMomentum v z (extendMomenta x) e := by
  unfold letterMomentum lineMomentum photonsOver
  simp only [prefixLetters, List.nil_append, count_ph_letters, Finset.sum_filter]
  congr 1
  let f : Photon → ComplexMomentum := fun l =>
    if (v.take (e + 1)).count (.photon l) = 1 then extendMomenta x l else 0
  calc
    _ = ∑ l : ↥w.toFinset, f l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [f, extendMomenta, dite_eq_left l.property]
    _ = ∑ l ∈ w.toFinset, f l := Finset.sum_coe_sort w.toFinset f
    _ = ∑ l : Photon, f l := by
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
      simp only [f, extendMomenta, dite_eq_right hl, ite_self]

/-- The value of a line at zero transfer. -/
private def lineValue (w : List Photon) (z : ℝ) (x : PhotonMomenta w) (u : List (Option Photon)) :
    SeSpinMatrix :=
  propagator (letterMomentum w z x u)

/-- The point matrices at fixed photon indices. -/
private def vertices {w : List Photon} (r : ↥w.toFinset → Fin 4) (μ : Fin 4) (b : Fin 3) :
    Point 4 → SeSpinMatrix :=
  referenceMatrix (fun i => if h : i ∈ w.toFinset then r ⟨i, h⟩ else 0) (gamma μ) (gamma b.succ)

/-- The prefix product with these momenta is the matrix of the word. -/
private theorem evaluate_eq_mats {w : List Photon} (z : ℝ) (x : PhotonMomenta w)
    (r : ↥w.toFinset → Fin 4) (μ : Fin 4) (b : Fin 3) (v : List (Point 4)) :
    evaluate (lineValue w z x) (vertices r μ b) [] v =
      wordMatrix v (fun e => propagator (lineMomentum v z (extendMomenta x) e)) (vertices r μ b) :=
          by
  rw [evaluate_eq_product]
  unfold wordMatrix
  apply congrArg (fun f : Fin v.length → SeSpinMatrix => (List.ofFn f).reverse.prod)
  funext i
  rw [lineValue, letterMomentum_eq_moms]

/-- Marking a word only adds a external vertex letter. -/
private theorem mem_of_mem_mark {w : List Photon} {p : Option ℕ} {l : Photon}
    (h : some l ∈ markedWord w p) : l ∈ w.toFinset := by
  rw [List.mem_toFinset]
  cases p with
  | none => simpa [markedWord] using h
  | some cut =>
    simp only [markedWord, List.append_assoc, List.cons_append, List.nil_append] at h
    rcases List.mem_append.mp h with hleft | hright
    · obtain ⟨l', hl', heq⟩ := List.mem_map.mp hleft
      cases heq
      exact (List.take_sublist cut w).subset hl'
    · rcases List.mem_cons.mp hright with hnone | hdrop
      · cases hnone
      · obtain ⟨l', hl', heq⟩ := List.mem_map.mp hdrop
        cases heq
        exact (List.drop_sublist cut w).subset hl'

/-- Both vertex conventions agree on original letters. -/
private theorem vertices_eq_gamma {w : List Photon} {p : Option ℕ} (r : ↥w.toFinset → Fin 4)
    (μ : Fin 4) (b : Fin 3) (i : Fin (markedWord w p).length) :
    gamma (match (markedWord w p).get i with
      | none => μ
      | some l => if h : l ∈ w.toFinset then r ⟨l, h⟩ else μ) =
        vertices r μ b (Point.ofMark ((markedWord w p).get i)) := by
  have hmem := List.get_mem (markedWord w p) i
  generalize (markedWord w p).get i = L at hmem ⊢
  cases L with
  | none => rfl
  | some l => simp [vertices, Point.ofMark, referenceMatrix, mem_of_mem_mark hmem]

/-- The external vertex is in a line's prefix exactly from its insertion index onward. -/
private theorem probe_mem_mark_take {w : List Photon} {cut : ℕ} (hc : cut ≤ w.length) (i : ℕ) :
    none ∈ (markedWord w (some cut)).take (i + 1) ↔ cut ≤ i := by
  simp only [markedWord, List.append_assoc, List.cons_append, List.nil_append]
  rw [List.take_append, List.mem_append, List.length_map, List.length_take, Nat.min_eq_left hc]
  have hleft : (none : Option Photon) ∉ ((w.take cut).map some).take (i + 1) := by
    intro hm
    rw [← List.map_take] at hm
    obtain ⟨l, _, heq⟩ := List.mem_map.mp hm
    cases heq
  rw [or_iff_right hleft]
  by_cases hi : cut ≤ i
  · have hdiff : i + 1 - cut = (i - cut) + 1 := by omega
    rw [hdiff, List.take_succ_cons]
    simp [hi]
  · have hdiff : i + 1 - cut = 0 := by omega
    rw [hdiff, List.take_zero]
    simp [hi]

/-- The sign of the transfer at a prefix, or zero for a word without a external vertex. -/
def transfer (p : Option ℕ) (u : List (Option Photon)) : ℂ :=
  if p.isNone then 0 else if none ∈ u then 1 / 2 else -1 / 2

/-- Counting letters or testing for the external vertex gives the same transfer coefficient. -/
private theorem transfer_mark {w : List Photon} {p : Option ℕ} (hp : IsPosition w p) (i : ℕ) :
    transfer p ((markedWord w p).take (i + 1)) =
      if p.isNone then 0 else if i < p.getD (markedWord w p).length then -1 / 2 else 1 / 2 := by
  cases p with
  | none => rfl
  | some cut =>
    have hc : cut ≤ w.length := Nat.le_of_lt hp.2
    simp only [transfer, Option.isNone_some, Bool.false_eq_true, ite_false, Option.getD_some,
      probe_mem_mark_take hc]
    by_cases hi : i < cut
    · simp [hi, not_le_of_gt hi]
    · simp [hi, le_of_not_gt hi]

/-- Negating the reference propagator gives the line with one transfer insertion. -/
private theorem neg_seCtProp_eq (c : ℂ) (q : ComplexMomentum) (b : Fin 3) :
    -seCtProp c q b = (⟨propagator q, c • (propagator q * gamma b.succ * propagator q)⟩ :
        SeCtDual) := by
  apply TrivSqZeroExt.ext
  · rfl
  · let P := (seCtProp c q b).fst
    change -(-(c • (P * gamma b.succ * P))) = c • ((-P) * gamma b.succ * (-P))
    simp only [neg_neg, neg_mul, mul_neg]

/-! ### The chain -/

/-- With photon indices fixed, the chain is the product on the word with unit points. -/
private theorem chain_eq_evaluate {w : List Photon} {p : Option ℕ} (hp : IsPosition w p)
    (j k : ℕ) (z : ℝ) (x : PhotonMomenta w) (b : Fin 3) (μ : Fin 4) :
    Reference.electronLine w p j k z x b μ =
      ∑ r : ↥w.toFinset → Fin 4, (∏ i, sdTraceMetricSign (r i)) •
        ∑ a ∈ Reference.massOrders (markedWord w p) (p.getD (markedWord w p).length) j k,
          evaluate (lineJet (lineValue w z x) (transfer p) (gamma b.succ))
            (fun t => TrivSqZeroExt.inl (vertices r μ b t)) [] (insertUnits (markedWord w p) a) :=
                by
  unfold Reference.electronLine
  dsimp only
  refine Finset.sum_congr rfl fun r _ => congrArg ((∏ i, sdTraceMetricSign (r i)) • ·) ?_
  refine Finset.sum_congr rfl fun a ha => ?_
  have hlast : ∀ i, i.val + 1 = (markedWord w p).length → a i = 0 :=
    (Finset.mem_filter.mp ha).2.1
  have hunit : (TrivSqZeroExt.inl (vertices r μ b .unit) : SeCtDual) = 1 := rfl
  rw [evaluate_spread _ _ hunit [] (markedWord w p) a hlast]
  apply congrArg (fun f : Fin (markedWord w p).length → SeCtDual => (List.ofFn f).reverse.prod)
  funext i
  simp only [List.nil_append]
  have hline :
      -seCtProp
        (if p.isNone then 0 else if i.val < p.getD (markedWord w p).length then -1 / 2 else 1 / 2)
        (letterMomentum w z x ((markedWord w p).take (i.val + 1))) b =
      lineJet (lineValue w z x) (transfer p) (gamma b.succ) ((markedWord w p).take (i.val + 1)) :=
          by
    unfold lineJet lineValue
    rw [transfer_mark hp]
    exact neg_seCtProp_eq _ _ _
  exact congrArg₂
    (fun (G : SeSpinMatrix) (S : SeCtDual) =>
      if i.val + 1 = (markedWord w p).length then TrivSqZeroExt.inl G
      else S ^ ((a i).val + 1) * TrivSqZeroExt.inl G)
    (vertices_eq_gamma (p := p) r μ b i) hline

/-- **The electron line of the reference is a sum over words.** -/
theorem electronLine_eq_sum_words :
    ∀ (T : Finset Photon) (w : List Photon), IsIrreducibleWord T w → ∀ p, IsPosition w p → ∀ (j k :
        ℕ) (z : ℝ) (x : PhotonMomenta w)
    (b : Fin 3) (μ : Fin 4),
  let cut := p.getD (markedWord w p).length
  let M := fun (v : List (Point 4)) (r : ↥w.toFinset → Fin 4) =>
    wordMatrix v (fun e => propagator (lineMomentum v z (extendMomenta x) e))
      (referenceMatrix (fun i => if h : i ∈ w.toFinset then r ⟨i,
          h⟩ else 0) (gamma μ) (gamma b.succ))
  (Reference.electronLine w p j k z x b μ).fst = ∑ r : ↥w.toFinset → Fin 4, (∏ i,
      sdTraceMetricSign (r i)) •
      ∑ a ∈ Reference.massOrders (markedWord w p) cut j k, M (insertUnits (markedWord w p) a) r ∧
  (p.isSome → (Reference.electronLine w p j k z x b μ).snd = ∑ r : ↥w.toFinset → Fin 4, (∏ i,
      sdTraceMetricSign (r i)) •
      ∑ a ∈ Reference.massOrders (markedWord w p) cut j k, let v := insertUnits (markedWord w p) a
        ∑ g ∈ Finset.range (lineCount v), (if Point.external ∈ v.take (g +
            1) then 1 / 2 else -1 / 2 : ℂ) •
          M (v.insertIdx (g + 1) .transfer) r) := by
  intro T w _ p hp j k z x b μ
  dsimp only
  rw [chain_eq_evaluate hp]
  constructor
  · simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_smul]
    refine Finset.sum_congr rfl fun r _ => congrArg ((∏ i, sdTraceMetricSign (r i)) • ·) ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evaluate_fst]
    exact evaluate_eq_mats z x r μ b _
  · intro hpSome
    simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul]
    refine Finset.sum_congr rfl fun r _ => congrArg ((∏ i, sdTraceMetricSign (r i)) • ·) ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evaluate_snd _ _ _ _ (show vertices r μ b .transfer = gamma b.succ from rfl)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [evaluate_eq_mats]
    have hpNone : p.isNone = false := by cases p <;> simp_all
    simp only [transfer, hpNone, Bool.false_eq_true, ite_false, probe_mem_prefix, vertices]

end

end QED.FourLoop.GroupV.Word

end
