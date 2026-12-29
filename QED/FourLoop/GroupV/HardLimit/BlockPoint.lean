/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.BlockPointPairings
public import QED.FourLoop.GroupV.HardLimit.BlockGeometry
public import QED.FourLoop.GroupV.HardLimit.ClosedTracePiece

/-!
# A hard block with one point that belongs to no hard photon

`limitIntegrand_block_of_loose`: such a block leaves its coefficient `onePointCoeff` times the point
itself. The pairings of the word split into those of the lines of the block and those of the other
lines (`BlockPoint.pairingSum_join`), and the trace of the block is a number times the factors of
the point (`BlockPoint.wordTrace_joinPairings`). This number is read off from a reference word with
the same block.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

namespace BlockPoint

attribute [local simp] innerLine_val outerLine_val innerLine_ne_outerLine outerLine_ne_innerLine
  innerLine_not_mem_map mem_firstLines joinPairings_innerLine joinPairings_outerLine
      mem_preimageLines
  mem_pairSubsets

section TraceCounts

/-- The number of times that an index occurs, as a sum over the points and the lines. -/
theorem countF_lineFactors (a : Point 4 → List (Factor ℝ)) (f : ℕ → Factor ℝ) (q p : ℕ)
    (W : PhotonWord) :
    countF q (lineFactors a f p W) =
      countF q (W.flatMap a) + ∑ e : Fin (lineCount W), countF q [f (p + e.val)] := by
  induction W generalizing p with
  | nil =>
    change 0 = ∑ e : Fin 0, countF q [f (p + e.val)]
    simp
  | cons x W ih =>
    cases W with
    | nil => simp [lineFactors, lineCount]
    | cons y W =>
      have hg : lineCount (x :: y :: W) = lineCount (y :: W) + 1 := by simp [lineCount]
      rw [lineFactors, ite_eq_right (List.cons_ne_nil _ _)]
      simp only [countF_append, List.flatMap_cons, ih]
      rw [hg, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      have hs : (∑ e : Fin (lineCount (y :: W)), countF q [f (p + (e.val + 1))]) =
          ∑ e : Fin (lineCount (y :: W)), countF q [f ((p + 1) + e.val)] := by
        congr 1
        funext e
        rw [Nat.add_right_comm p 1, Nat.add_assoc]
      rw [hs]
      omega

/-- An index occurs at a line if the line is paired and this is the index of its pair. -/
theorem countF_lineFactor {n : ℕ} (q : ℕ) (name : ℕ → ℕ) (M : ℕ → ℝ)
    (σ : Equiv.Perm (Fin n)) (e : Fin n) :
    countF q [lineFactor name M σ e.val] =
      if σ e ≠ e ∧ name (min e (σ e)).val = q then 1 else 0 := by
  rw [lineFactor, dite_eq_left e.isLt]
  change countF q [if σ e = e then .prop (M e) else .site (.idx (name (min e (σ e)).val))] = _
  by_cases he : σ e = e <;> simp [he]

/-- The index of a pair occurs twice at the lines. -/
theorem sum_countF_lineFactor {n : ℕ} (q : ℕ) (name : ℕ → ℕ)
    (hi : Function.Injective name) (hn : ∀ j, 6 ≤ name j) (M : ℕ → ℝ)
    (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) :
    (∑ e : Fin n, countF q [lineFactor name M σ e.val]) = 0 ∨
      (6 ≤ q ∧ (∑ e : Fin n, countF q [lineFactor name M σ e.val]) = 2) := by
  simp only [countF_lineFactor]
  rw [Finset.sum_boole]
  let U := Finset.univ.filter (fun e : Fin n => σ e ≠ e ∧ name (min e (σ e)).val = q)
  change U.card = 0 ∨ 6 ≤ q ∧ U.card = 2
  rcases U.eq_empty_or_nonempty with h | ⟨e, he⟩
  · exact Or.inl (by simp [h])
  · have he' := (Finset.mem_filter.mp he).2
    refine Or.inr ⟨he'.2 ▸ hn _, Finset.card_eq_two.mpr ⟨e, σ e, he'.1.symm, ?_⟩⟩
    ext f
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hf
      have hmin : min f (σ f) = min e (σ e) := Fin.ext (hi (hf.2.trans he'.2.symm))
      have casesMin (x y : Fin n) : min x y = x ∨ min x y = y := by
        rcases le_total x y with h | h
        · exact Or.inl (min_eq_left h)
        · exact Or.inr (min_eq_right h)
      rcases casesMin f (σ f) with h | h <;> rcases casesMin e (σ e) with h' | h'
      · exact Or.inl (h.symm.trans (hmin.trans h'))
      · exact Or.inr (h.symm.trans (hmin.trans h'))
      · exact Or.inr (by
          have heq := congrArg σ (h.symm.trans (hmin.trans h'))
          rwa [hσ f] at heq)
      · exact Or.inl (σ.injective (h.symm.trans (hmin.trans h')))
    · rintro (rfl | rfl)
      · exact he'
      · rw [hσ e, min_comm]
        exact ⟨he'.1.symm, he'.2⟩

/-- The factors of a word with closed indices are paired for each pairing of the lines. -/
theorem pairedF_lineFactors {W : PhotonWord} {pr ki : Letter ℝ} {F : List (Factor ℝ)}
    (hF : HasClosedIndices F pr ki W) {name : ℕ → ℕ} (hi : Function.Injective name)
    (hn : ∀ j, 6 ≤ name j) {M : ℕ → ℝ} {σ : Equiv.Perm (Fin (lineCount W))}
    (hσ : Function.Involutive σ) :
    PairedF (F ++ lineFactors (pointFactors pr ki) (lineFactor name M σ) 0 W) := by
  intro q
  rw [countF_append, countF_lineFactors]
  simp only [Nat.zero_add]
  rcases sum_countF_lineFactor q name hi hn M σ hσ with h | ⟨hq, h⟩
  · simpa only [h, Nat.add_zero, ← countF_append] using hF.2 q
  · obtain ⟨hFq, hpr, hki⟩ := hF.1 q (by omega)
    right
    simp [hFq, countF_pointFactors_of_six_le W hq hpr hki, h]

/-- The factors of a hard block with a unit point are paired and do not use the index 0. -/
theorem pairedF_hardPoints {L R : PhotonWord} (hLR : ∀ z ∈ L ++ R, ∃ i : Photon, z = .photon i)
    (hc : ∀ i : Photon, (L ++ R).count (.photon i) = 0 ∨ (L ++ R).count (.photon i) = 2)
    (pr ki : Letter ℝ) {name : ℕ → ℕ} (hi : name.Injective) (hn : ∀ j, 6 ≤ name j) {k : ℕ}
    (hk : lineCount (L ++ Point.unit :: R) = k) {τ : Equiv.Perm (Fin k)}
    (hτ : Function.Involutive τ) :
    PairedF (lineFactors (pointFactors pr ki) (lineFactor name (fun _ => 0) τ) 0 (L ++
        Point.unit :: R)) ∧
    countF 0 (lineFactors (pointFactors pr ki) (lineFactor name (fun _ => 0) τ) 0 (L ++
        Point.unit :: R)) = 0 := by
  subst k
  have hsite : (L ++ Point.unit :: R).flatMap (pointFactors pr ki) = (L ++ R).flatMap (pointFactors
      pr ki) := by
    simp [pointFactors, List.flatMap_append]
  have hc' (q : ℕ) := countF_pointFactors_of_photons (L ++ R) hLR pr ki q
  have countAt (q : ℕ) := sum_countF_lineFactor q name hi hn (fun _ => 0) τ hτ
  refine ⟨fun q => ?_, ?_⟩
  · rw [countF_lineFactors, hsite, hc']
    simp only [Nat.zero_add]
    rcases countAt q with hl | ⟨hq, hl⟩
    · rw [hl, add_zero]
      split
      · exact hc _
      · exact Or.inl rfl
    · rw [hl, dite_eq_right (show ¬ (2 ≤ q ∧ q < 6) by omega)]
      exact Or.inr rfl
  · rw [countF_lineFactors, hsite, hc']
    simp only [Nat.zero_add]
    rcases countAt 0 with hl | ⟨hq, _⟩
    · simp [hl]
    · omega

/-- All factors of a hard block are index letters if all its lines are paired. -/
theorem exists_index_of_hardPoints {W : PhotonWord} {pr ki : Letter ℝ} {name : ℕ → ℕ}
    (hW : ∀ x ∈ W, x = .unit ∨ ∃ i : Photon, x = .photon i)
    {k : ℕ} (hk : lineCount W = k) {τ : Equiv.Perm (Fin k)} (hτ : ∀ e, τ e ≠ e) :
    ∀ z ∈ lineFactors (pointFactors pr ki) (lineFactor name (fun _ => 0) τ) 0 W,
      ∃ q, z = .site (.idx q) := by
  subst k
  have hall (l : PhotonWord) (p : ℕ) (hW' : ∀ x ∈ l, x = .unit ∨ ∃ i : Photon, x = .photon i)
      (hle : p + lineCount l ≤ lineCount W) :
      ∀ z ∈ lineFactors (pointFactors pr ki) (lineFactor name (fun _ => 0) τ) p l,
        ∃ q, z = .site (.idx q) := by
    induction l generalizing p with
    | nil => simp [lineFactors]
    | cons x xs ih =>
      intro z hz
      simp only [lineFactors, List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · apply ih (p + 1) (fun x hx => hW' x (List.mem_cons_of_mem _ hx)) _ z hz
        by_cases he : xs = []
        · subst xs; simp [lineFactors] at hz
        · have hpos : 0 < xs.length := List.length_pos_iff.mpr he
          simp only [lineCount, List.length_cons] at hle ⊢
          omega
      · split at hz
        · simp at hz
        · have hpos : 0 < xs.length := List.length_pos_iff.mpr ‹xs ≠ []›
          have hp : p < lineCount W := by simp only [lineCount, List.length_cons] at hle ⊢; omega
          simp only [List.mem_singleton] at hz
          rw [hz, lineFactor, dite_eq_left hp, ite_eq_right (hτ ⟨p, hp⟩)]
          exact ⟨_, rfl⟩
      · rcases hW' x (by simp) with rfl | ⟨i, rfl⟩ <;> simp_all [pointFactors]
  exact hall W 0 hW (by simp)

/-- The word of the block alone, with a unit point or an external point in place of its other point.
-/
def referenceWord (L R : PhotonWord) (x : Point 4) : PhotonWord :=
  L ++ (if x = .unit then Point.unit else Point.external) :: R

/-- The outer factor of the reference word. -/
def referenceOuter (x : Point 4) : List (Factor ℝ) := if x = .unit then [] else [externalFactor]

/-- The trace of the reference word without the block. -/
def referenceNorm (d : ℝ) (x : Point 4) : ℝ := if x = .unit then 4 else -(4 * d)

/-- The trace of the unit matrix. -/
theorem wordTrace_nil_eq (d : ℝ) : wordTrace d traceForm 1 [] = 4 := by
  rw [wordTrace_eq_ev, ev_nil, letterTrace_nil]

/-- The trace of the square of the vertex. -/
theorem wordTrace_external_external (d : ℝ) :
    wordTrace d traceForm 1 [externalFactor, externalFactor] = -(4 * d) := by
  simp only [externalFactor, wordTrace_eq_ev, ev_site, ev_nil, letterTrace_cons, con, pairing,
      ite_true,
    joined, List.map_nil, letterTrace_nil]
  ring

/-- A hard block in a trace is a number times the factors of its other point. The number is the
quotient for the reference word. -/
theorem wordTrace_contract_block {d : ℝ} (hd : d ≠ 0) (L₁ L₂ a c : List (Factor ℝ)) (x : Point 4)
    (pr ki : Letter ℝ) (hpure : ∀ z ∈ L₁ ++ L₂, ∃ q, z = .site (.idx q))
    (hclosed : PairedF (L₁ ++ L₂)) (hzero : countF 0 (L₁ ++ L₂) = 0)
    (hfull : PairedF (a ++ L₁ ++ pointFactors pr ki x ++ L₂ ++ c)) :
    wordTrace d traceForm 1 (a ++ L₁ ++ pointFactors pr ki x ++ L₂ ++ c) =
      (wordTrace d traceForm 1
        (referenceOuter x ++ L₁ ++ pointFactors (n := 4) (.idx 0) (.idx 1) (if x =
            .unit then Point.unit else Point.external) ++ L₂) /
          referenceNorm d x) * wordTrace d traceForm 1 (a ++ pointFactors pr ki x ++ c) := by
  have hadd (q : ℕ) : countF q (a ++ L₁ ++ pointFactors pr ki x ++ L₂ ++ c) =
      countF q (L₁ ++ L₂) + countF q (a ++ pointFactors pr ki x ++ c) := by
    simp only [countF_append]
    omega
  have hdis (q : ℕ) (h : countF q (L₁ ++ L₂) ≠ 0) :
      countF q (a ++ pointFactors pr ki x ++ c) = 0 := by
    have hf := hfull q
    rw [hadd] at hf
    rcases hclosed q with hc | hc <;> omega
  have slowPart : PairedF (a ++ pointFactors pr ki x ++ c) := by
    intro q
    by_cases hq : countF q (L₁ ++ L₂) = 0
    · simpa only [hadd, hq, zero_add] using hfull q
    · exact Or.inl (hdis q hq)
  obtain ⟨⟨κ, hκ⟩, ⟨η, hη⟩⟩ := wordTrace_closed_piece d L₁ L₂ hpure hclosed
  by_cases hu : x = .unit
  · subst x
    have href := hη [] [] (fun q _ => countF_nil q) (fun q => Or.inl (countF_nil q))
    simp only [List.nil_append, List.append_nil, wordTrace_nil_eq] at href
    have hmain := hη a c (by simpa only [pointFactors, List.append_nil] using hdis)
      (by simpa only [pointFactors, List.append_nil] using slowPart)
    simp only [referenceOuter, referenceNorm, ite_true, pointFactors, List.append_nil,
        List.nil_append]
    rw [href, mul_div_cancel_right₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    exact hmain
  · obtain ⟨z, hz⟩ : ∃ z : Letter ℝ, pointFactors pr ki x =
        [.site z] := by cases x <;> simp_all [pointFactors]
    have htest (q : ℕ) : countF q ([externalFactor, externalFactor] : List (Factor ℝ)) = if q =
        0 then 2 else 0 := by
      by_cases hq : q = 0
      · subst q; simp [externalFactor]
      · simp [externalFactor, hq, Ne.symm hq]
    have hd0 (q : ℕ) (h : countF q (L₁ ++ L₂) ≠ 0) : countF q [externalFactor, externalFactor] =
        0 := by
      rw [htest, ite_eq_right (show q ≠ 0 from fun he => h (he.symm ▸ hzero))]
    have hp0 : PairedF ([externalFactor, externalFactor] : List (Factor ℝ)) := fun q =>
        by rw [htest]; split <;> simp
    have href := hκ [externalFactor] [] (.idx 0) (by simpa [externalFactor] using hd0)
        (by simpa [externalFactor] using hp0)
    have href' : wordTrace d traceForm 1 ([externalFactor] ++ L₁ ++ [externalFactor] ++ L₂) = κ *
        -(4 * d) := by
      rw [← wordTrace_external_external d]
      simpa only [externalFactor, List.append_nil, List.append_assoc, List.cons_append,
          List.nil_append] using href
    have hmain := hκ a c z (by
      simpa only [hz, List.append_assoc, List.cons_append, List.nil_append] using hdis)
      (by simpa only [hz, List.append_assoc, List.cons_append, List.nil_append] using slowPart)
    simp only [referenceOuter, referenceNorm, ite_eq_right hu, hz]
    change wordTrace d traceForm 1 (a ++ L₁ ++ [.site z] ++ L₂ ++ c) =
      wordTrace d traceForm 1 ([externalFactor] ++ L₁ ++ [externalFactor] ++ L₂) / -(4 * d) *
        wordTrace d traceForm 1 (a ++ [.site z] ++ c)
    rw [href', mul_div_cancel_right₀ _ (by exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hd))]
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using hmain

end TraceCounts

/-- The number of lines of a word around one of its points. -/
theorem lineCount_split (L R : PhotonWord) (x : Point 4) :
    lineCount (L ++ x :: R) = L.length + R.length := by
  simp only [lineCount, List.length_append, List.length_cons]
  omega

/-- The factors of the word `P ++ (L ++ x :: R) ++ Q` around the block and around the point `x`. -/
theorem lineFactors_join (P L R Q : PhotonWord) (x : Point 4)
    (a b : Point 4 → List (Factor ℝ)) (f fB fO : ℕ → Factor ℝ)
    (hsite : ∀ x ∈ L ++ R, a x = b x)
    (hB : ∀ e < L.length + R.length, f (P.length + e) = fB e)
    (hO : ∀ e < P.length + Q.length, f (lineAfterInsert P.length (L.length + R.length) e) = fO e) :
    lineFactors a f 0 (P ++ (L ++ x :: R) ++ Q) =
      factorsAfter a fO P.length Q ++ factorsAfter b fB L.length R ++ a x ++
      factorsBefore b fB 0 L ++ factorsBefore a fO 0 P := by
  have hw : P ++ (L ++ x :: R) ++ Q = (P ++ L) ++ x :: (R ++ Q) := by simp [List.append_assoc]
  rw [hw, lineFactors_split]
  simp only [factorsBefore, factorsAfter, pointsReversed_append, Nat.zero_add, List.length_append]
  have hQ : factorsAfter a f (P.length + L.length + R.length) Q = factorsAfter a fO P.length Q := by
    apply pointsReversed_congr
    intro j hj z _
    have he := hO (P.length + j) (by omega)
    rw [lineAfterInsert, ite_eq_right (by omega)] at he
    rw [show P.length + L.length + R.length + j = P.length + j + (L.length + R.length) by omega, he]
  have hR : factorsAfter a f (P.length + L.length) R = factorsAfter b fB L.length R := by
    apply pointsReversed_congr
    intro j hj z hz
    rw [Nat.add_assoc, hB _ (by omega), hsite z (List.mem_append_right _ hz)]
  have hL : factorsBefore a f P.length L = factorsBefore b fB 0 L := by
    apply pointsReversed_congr
    intro j hj z hz
    rw [hB _ (by omega), hsite z (List.mem_append_left _ hz), Nat.zero_add]
  have hP : factorsBefore a f 0 P = factorsBefore a fO 0 P := by
    apply pointsReversed_congr
    intro j hj z _
    have he := hO j (by omega)
    rw [lineAfterInsert, ite_eq_left hj] at he
    rw [Nat.zero_add, he]
  simp only [factorsBefore, factorsAfter] at hQ hR hL hP
  rw [hQ, hR, hL, hP]
  simp only [List.append_assoc]

/-- The trace of the reference word for a pairing of the lines of the block. -/
def referenceTrace (d : ℝ) (x : Point 4) (L R : PhotonWord) {k : ℕ}
    (τ : Equiv.Perm (Fin k)) : ℝ :=
  wordTrace d traceForm 1 (referenceOuter x ++ lineFactors (pointFactors (.idx 0) (.idx 1))
    (lineFactor (fun e => 6 + e) (fun _ => 0) τ) 0 (referenceWord L R x))

/-- **The trace for a joined pairing** is the trace of the word without the block times the
normalized trace of the reference word. -/
theorem wordTrace_joinPairings {d : ℝ} (hd : d ≠ 0)
    (P L R Q : PhotonWord) (x : Point 4) (pr ki : Letter ℝ) (F : List (Factor ℝ)) (M M' : ℕ → ℝ)
    {k : ℕ} (hk : k = L.length + R.length)
    (hn : lineCount (P ++ (L ++ x :: R) ++ Q) = k + lineCount (P ++ x :: Q))
    (hF : HasClosedIndices F pr ki (P ++ (L ++ x :: R) ++ Q))
    (hLR : ∀ z ∈ L ++ R, ∃ i : Photon, z = .photon i)
    (hcount : ∀ i : Photon, (L ++ R).count (.photon i) = 0 ∨ (L ++ R).count (.photon i) = 2)
    (hmean : ∀ e < lineCount (P ++ x :: Q), M (lineAfterInsert P.length k e) = M' e)
    (τ : Equiv.Perm (Fin k)) (σ' : Equiv.Perm (Fin (lineCount (P ++ x :: Q))))
    (hτ : τ ∈ pairingsOff k ∅) (hσ' : σ' ∈ pairings (lineCount (P ++ x :: Q)))
    (hp : P.length ≤ lineCount (P ++ x :: Q)) :
    let E := lineSplitEquiv P.length hp hn
    wordTrace d traceForm 1 (F ++ wordFactorsWithMeans (P ++ (L ++ x :: R) ++ Q) pr ki M
        (joinPairings E τ σ')) =
      (referenceTrace d x L R τ / referenceNorm d x) *
        wordTrace d traceForm 1 (F ++ wordFactorsWithMeans (P ++ x :: Q) pr ki M' σ') := by
  let p := P.length
  let E := lineSplitEquiv p hp hn
  let σ := joinPairings E τ σ'
  have hτ' := (mem_pairingsOff_empty_iff τ).mp hτ
  have hσ'' := (mem_pairings_iff σ').mp hσ'
  let f := lineFactor (fun e => 6 + e) M σ
  let fB := lineFactor (fun e => 6 + (p + e)) (fun _ => 0) τ
  let fO := lineFactor (fun e => 6 + lineAfterInsert p k e) M' σ'
  let α := F ++ factorsAfter (pointFactors pr ki) fO p Q
  let γ := factorsBefore (pointFactors pr ki) fO 0 P
  let L₁ := factorsAfter (pointFactors (.idx 0) (.idx 1)) fB L.length R
  let L₂ := factorsBefore (pointFactors (.idx 0) (.idx 1)) fB 0 L
  have hB (e : ℕ) (he : e < k) : f (p + e) = fB e := by
    let j : Fin k := ⟨e, he⟩
    exact lineFactor_of_strictMono (innerLine E) (innerLine_strictMono p hp hn) _ _ _ _ σ τ
      (joinPairings_innerLine E τ σ') (fun g hg => (hτ'.2 g hg).elim) (fun _ => rfl) j
  have hO (e : ℕ) (he : e < lineCount (P ++ x :: Q)) : f (lineAfterInsert p k e) = fO e := by
    let j : Fin (lineCount (P ++ x :: Q)) := ⟨e, he⟩
    exact lineFactor_of_strictMono (outerLine E) (outerLine_strictMono p hp hn) _ _ _ _ σ σ'
      (joinPairings_outerLine E τ σ') (fun g _ => hmean g g.isLt) (fun _ => rfl) j
  have hword : F ++ lineFactors (pointFactors pr ki) f 0 (P ++ (L ++ x :: R) ++ Q) =
      α ++ L₁ ++ pointFactors pr ki x ++ L₂ ++ γ := by
    rw [lineFactors_join P L R Q x (pointFactors pr ki) (pointFactors (.idx 0) (.idx 1)) f fB fO]
    · simp only [α, γ, L₁, L₂, p, List.append_assoc]
    · intro z hz
      obtain ⟨i, rfl⟩ := hLR z hz
      rfl
    · simpa only [p, ← hk] using hB
    · simpa only [p, ← hk, ← lineCount_split P Q x] using hO
  have hbase : lineFactors (pointFactors (.idx 0) (.idx 1)) fB 0 (L ++ Point.unit :: R) = L₁ ++
      L₂ := by
    simpa [L₁, L₂, pointFactors] using lineFactors_split (pointFactors (.idx 0) (.idx 1)) fB 0 L R
        Point.unit
  have hpure : ∀ z ∈ L₁ ++ L₂, ∃ q, z = .site (.idx q) := by
    rw [← hbase]
    apply exists_index_of_hardPoints _ ((lineCount_split _ _ _).trans hk.symm) hτ'.2
    intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact Or.inr (hLR y (List.mem_append_left _ hy))
    · exact Or.inl rfl
    · exact Or.inr (hLR y (List.mem_append_right _ hy))
  have hclosed : PairedF (L₁ ++ L₂) ∧ countF 0 (L₁ ++ L₂) = 0 := by
    rw [← hbase]
    exact pairedF_hardPoints hLR hcount (.idx 0) (.idx 1)
      (name := fun e => 6 + (p + e)) (fun _ _ h => Nat.add_left_cancel (Nat.add_left_cancel h))
      (fun _ => Nat.le_add_right 6 _)
      ((lineCount_split _ _ _).trans hk.symm) hτ'.1
  have hfull : PairedF (α ++ L₁ ++ pointFactors pr ki x ++ L₂ ++ γ) := by
    rw [← hword]
    exact pairedF_lineFactors hF (name := fun e => 6 + e) (fun _ _ h => Nat.add_left_cancel h)
      (fun _ => Nat.le_add_right 6 _) (joinPairings_involutive hτ'.1 hσ'')
  have ht :
      wordTrace d traceForm 1 (referenceOuter x ++ L₁ ++
        pointFactors (n := 4) (.idx 0) (.idx 1) (if x = .unit then Point.unit else Point.external)
            ++ L₂) =
        referenceTrace d x L R τ := by
    unfold referenceTrace
    rw [← wordTrace_renameIndex d (fun e => p + e) (fun _ _ h => Nat.add_left_cancel h)]
    · unfold referenceWord
      rw [lineFactors_split]
      simp only [L₁, L₂, Nat.zero_add, List.append_assoc, fB]
    · intro q hq
      by_cases hu : x = .unit <;> simp [referenceOuter, hu, externalFactor, show (0 : ℕ) ≠ q
          by omega,
        show (1 : ℕ) ≠ q by omega]
  have ho : wordTrace d traceForm 1 (α ++ pointFactors pr ki x ++ γ) =
      wordTrace d traceForm 1 (F ++ wordFactorsWithMeans (P ++ x :: Q) pr ki M' σ') := by
    rw [wordFactorsWithMeans_eq_lineFactors, ← wordTrace_renameIndex d (lineAfterInsert p k)
        (lineAfterInsert_strictMono p k).injective]
    · rw [lineFactors_split]
      simp only [α, γ, p, fO, Nat.zero_add, List.append_assoc]
    · exact fun q hq => hF.1 q (by omega)
  change wordTrace d traceForm 1 (F ++ wordFactorsWithMeans _ pr ki M σ) = _
  rw [wordFactorsWithMeans_eq_lineFactors, show lineFactor (fun e => 6 + e) M σ = f from rfl, hword,
    wordTrace_contract_block hd L₁ L₂ α γ x pr ki hpure hclosed.1 hclosed.2 hfull, ht, ho]

section PairSum

variable {k m n : ℕ}

/-- The product of the covariances of the pairs in a set. -/
def pairWeight (K : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) :
    ℝ :=
  ∏ e ∈ J, K e (σ e) / 2

/-- A term of the limit: some pairs have leading covariances, the others have the next order. -/
def pairingTerm (K O : Fin n → Fin n → ℝ) (T : Equiv.Perm (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) : ℝ :=
  pairWeight K σ J * pairWeight O σ (firstLines σ \ J) * T σ

/-- The sum over the pairings and over the sets of pairs with leading covariances. -/
def pairingSum (a b : ℕ) (K O : Fin n → Fin n → ℝ)
    (T : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  ∑ σ ∈ pairings n, ∑ J ∈ pairSubsets a b σ, pairingTerm K O T σ J

/-- The sum over the pairings of all lines of the block. -/
def perfectSum (K : Fin k → Fin k → ℝ) (T : Equiv.Perm (Fin k) → ℝ) : ℝ :=
  ∑ τ ∈ pairingsOff k ∅, pairWeight K τ (firstLines τ) * T τ

/-- The covariances of a joined pairing are those of the block times those of the other lines. -/
theorem pairingTerm_join {E : Fin k ⊕ Fin m ≃ Fin n}
    (hB : StrictMono (innerLine E)) (hO : StrictMono (outerLine E))
    (K O : Fin n → Fin n → ℝ) (K' O' : Fin m → Fin m → ℝ) (KB : Fin k → Fin k → ℝ)
    (hKB : ∀ e f, K (innerLine E e) (innerLine E f) = KB e f)
    (hKo : ∀ e f, K (outerLine E e) (outerLine E f) = K' e f)
    (hOo : ∀ e f, O (outerLine E e) (outerLine E f) = O' e f)
    (T : Equiv.Perm (Fin n) → ℝ) (T' : Equiv.Perm (Fin m) → ℝ) (TB : Equiv.Perm (Fin k) → ℝ)
    (τ : Equiv.Perm (Fin k)) (σ' : Equiv.Perm (Fin m)) (J' : Finset (Fin m))
    (hTrace : T (joinPairings E τ σ') = TB τ * T' σ') :
    pairingTerm K O T (joinPairings E τ σ') (joinFirstLines E τ J') =
      (pairWeight KB τ (firstLines τ) * TB τ) * pairingTerm K' O' T' σ' J' := by
  unfold pairingTerm
  rw [hTrace, firstLines_sdiff_joinFirstLines E hB hO]
  unfold pairWeight
  rw [joinFirstLines, Finset.prod_union (disjoint_innerLine_outerLine E _ _)]
  simp only [Finset.prod_map, joinPairings_innerLine, joinPairings_outerLine, hKB, hKo, hOo]
  ring

/-- **The sum over the pairings of a word with a hard block** is the sum over the pairings of the
block times that over the pairings of the other lines. -/
theorem pairingSum_join {E : Fin k ⊕ Fin m ≃ Fin n}
    (hB : StrictMono (innerLine E)) (hO : StrictMono (outerLine E))
    {a b a' b' c : ℕ} (hk : k = 2 * c) (ha : a = c + a') (hb : b = k + b')
    (K O : Fin n → Fin n → ℝ) (K' O' : Fin m → Fin m → ℝ) (KB : Fin k → Fin k → ℝ)
    (hcross : ∀ e f, K (innerLine E e) (outerLine E f) = 0 ∧
      K (outerLine E f) (innerLine E e) = 0)
    (hKB : ∀ e f, K (innerLine E e) (innerLine E f) = KB e f)
    (hKo : ∀ e f, K (outerLine E e) (outerLine E f) = K' e f)
    (hOo : ∀ e f, O (outerLine E e) (outerLine E f) = O' e f)
    (hbound : ∀ σ' ∈ pairings m, ∀ J' ⊆ firstLines σ',
      (∀ f ∈ J', K' f (σ' f) ≠ 0) → J'.card + a' ≤ b')
    (T : Equiv.Perm (Fin n) → ℝ) (T' : Equiv.Perm (Fin m) → ℝ) (TB : Equiv.Perm (Fin k) → ℝ)
    (hTrace : ∀ τ ∈ pairingsOff k ∅, ∀ σ' ∈ pairings m, T (joinPairings E τ σ') = TB τ * T' σ') :
    pairingSum a b K O T = perfectSum KB TB * pairingSum a' b' K' O' T' := by
  unfold pairingSum perfectSum
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let joinIndex (z : Equiv.Perm (Fin k) × (Σ _ : Equiv.Perm (Fin m), Finset (Fin m))) :
      (Σ _ : Equiv.Perm (Fin n), Finset (Fin n)) :=
    ⟨joinPairings E z.1 z.2.1, joinFirstLines E z.1 z.2.2⟩
  symm
  refine Finset.sum_bij_ne_zero (fun z _ _ => joinIndex z) ?_ ?_ ?_ ?_
  · intro z hz _
    simp only [Finset.mem_product, Finset.mem_sigma] at hz ⊢
    obtain ⟨hτ, hσ', hJ'⟩ := hz
    exact ⟨(mem_pairings_iff _).mpr (joinPairings_involutive ((mem_pairingsOff_empty_iff _).mp hτ).1
      ((mem_pairings_iff _).mp hσ')), joinFirstLines_mem hB hO hk ha hb hτ hJ'⟩
  · intro z _ _ w _ _ h
    have hpair := joinPairings_injective (congrArg Sigma.fst h)
    have hJ := congrArg (fun u : (Σ _ : Equiv.Perm (Fin n), Finset (Fin n)) => u.2) h
    apply Prod.ext hpair.1
    apply Sigma.ext hpair.2
    apply heq_of_eq
    ext e
    have he := congrArg (fun J : Finset (Fin n) => outerLine E e ∈ J) hJ
    simpa [joinIndex, joinFirstLines, Finset.mem_map'] using he
  · intro z hz hnz
    obtain ⟨hσ, hJ⟩ := Finset.mem_sigma.mp hz
    have hK : ∀ e ∈ z.2, K e (z.1 e) ≠ 0 := by
      intro e he hzero
      have hw : pairWeight K z.1 z.2 = 0 := Finset.prod_eq_zero he (by simp [hzero])
      exact hnz (by simp [pairingTerm, hw])
    obtain ⟨τ, hτ, σ', hσ', J', hJ', hjoin, hroots⟩ :=
      exists_eq_join_of_ne_zero hB hO hk ha hb K K' hcross hKo hbound ((mem_pairings_iff _).mp hσ)
          hJ hK
    let w := (τ, (⟨σ', J'⟩ : Σ _ : Equiv.Perm (Fin m), Finset (Fin m)))
    have hw : w ∈ (pairingsOff k ∅) ×ˢ (pairings m).sigma (pairSubsets a' b') :=
      Finset.mem_product.mpr ⟨hτ, Finset.mem_sigma.mpr ⟨hσ', hJ'⟩⟩
    have hEq : joinIndex w = z := Sigma.ext hjoin.symm (heq_of_eq hroots.symm)
    refine ⟨w, hw, ?_, hEq⟩
    intro hzero
    apply hnz
    rw [← hEq]
    exact (pairingTerm_join hB hO K O K' O' KB hKB hKo hOo T T' TB τ σ' J'
      (hTrace τ hτ σ' hσ')).trans hzero
  · intro z hz _
    obtain ⟨hτ, hσ', _⟩ := by simpa only [Finset.mem_product, Finset.mem_sigma] using hz
    exact (pairingTerm_join hB hO K O K' O' KB hKB hKo hOo T T' TB _ _ _
      (hTrace _ hτ _ hσ')).symm

end PairSum

/-- The limit of the integrand as such a sum. -/
theorem limitIntegrand_eq_pairingSum (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (s : Fin (lineCount v) → ℝ) :
    limitIntegrand S v d t F pr ki s =
      (∏ i ∈ photonsOf v, t i) * (-1) ^ lineCount v * ((leadingGram S v t s).det ^ (-d / 2) *
          Real.exp (-leadingExponent S v t s)) *
        pairingSum (hardPhotonCount S v) (hardLineCount S v)
          (fun e f => innerPairing S v t s e f) (fun e f => outerPairing S v t s e f)
          (fun σ => wordTrace d traceForm 1 (F ++ wordFactorsWithMeans v pr ki (leadingMean S v t s)
              σ)) := rfl

/-- Another point that is not a photon end does not change the photons over the lines. -/
theorem count_take_of_not_photon (L R : PhotonWord) {x y : Point 4} (i : Photon)
    (hx : x ≠ .photon i) (hy : y ≠ .photon i) (e : ℕ) :
    ((L ++ x :: R).take e).count (.photon i) = ((L ++ y :: R).take e).count (.photon i) := by
  induction L generalizing e with
  | nil =>
    cases e with
    | zero => rfl
    | succ e => simp [hx, hy]
  | cons a L ih =>
    cases e with
    | zero => rfl
    | succ e => simp [List.count_cons, ih]

/-- A point that is not a photon end does not change the Gaussian data. -/
theorem gram_of_not_photon (L R : PhotonWord) {x y : Point 4} (hx : ∀ i : Photon, x ≠ .photon i)
    (hy : ∀ i : Photon, y ≠ .photon i) (t : Times) (s : ℕ → ℝ) :
    gram (L ++ x :: R) t (fun e => s e) = gram (L ++ y :: R) t (fun e => s e) ∧
    ∀ e f,
    gramInv (L ++ x :: R) t (fun e => s e) (lineVector (L ++ x :: R) e) (lineVector (L ++ x :: R) f)
        =
      gramInv (L ++ y :: R) t (fun e => s e) (lineVector (L ++ y :: R) e) (lineVector (L ++ y :: R)
          f) := by
  have hrow (e : ℕ) : lineVector (L ++ x :: R) e = lineVector (L ++ y :: R) e := by
    funext i
    unfold lineVector photonsOver
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, count_take_of_not_photon L R i (hx i)
        (hy i)]
  have ht : photonTime (L ++ x :: R) t = photonTime (L ++ y :: R) t := by
    funext i
    simp [photonTime, Ne.symm (hx i), Ne.symm (hy i)]
  have hA : gram (L ++ x :: R) t (fun e => s e) = gram (L ++ y :: R) t (fun e => s e) := by
    simp only [gram, ht, hrow]
    let g (e : ℕ) := s e • Matrix.vecMulVec (lineVector (L ++ y :: R) e) (lineVector (L ++ y :: R)
        e)
    change _ + (∑ e : Fin (lineCount (L ++ x :: R)), g e) = _ + ∑ e : Fin (lineCount (L ++ y :: R)),
        g e
    rw [Fin.sum_univ_eq_sum_range g _, Fin.sum_univ_eq_sum_range g _, lineCount_split,
        lineCount_split]
  exact ⟨hA, fun e f => by simp only [gramInv, hA, hrow]⟩

/-- The covariance of two lines of the block with a unit point in place of its other point. -/
def blockCovariance (L R : PhotonWord) (t : Times) (s : ℕ → ℝ) (e f : ℕ) : ℝ :=
  gramInv (L ++ Point.unit :: R) t (fun j => s j) (lineVector (L ++ Point.unit :: R) e)
      (lineVector (L ++ Point.unit :: R) f)

/-- The integrand of the reference word as a sum over the pairings of its lines. -/
theorem masslessIntegrand_reference (L R : PhotonWord) (x : Point 4) (d : ℝ) (t : Times) (s : ℕ → ℝ)
    {k : ℕ} (hk : k = L.length + R.length) :
    masslessIntegrand (referenceWord L R x) d (referenceOuter x) ∅ t (fun e => s e) / referenceNorm
        d x =
      (-1) ^ k * (gram (L ++ Point.unit :: R) t (fun e => s e)).det ^ (-d / 2) *
        perfectSum (fun (e f : Fin k) => blockCovariance L R t s e f)
          (fun τ => referenceTrace d x L R τ / referenceNorm d x) := by
  have hph (i : Photon) : (if x = .unit then Point.unit else Point.external) ≠ .photon i := by
    split <;> simp
  have hG := gram_of_not_photon L R (y := Point.unit) hph (fun i => by simp) t s
  have hA : gram (referenceWord L R x) t (fun e => s e) = gram (L ++ Point.unit :: R) t (fun e =>
      s e) := hG.1
  have hcov (e f : ℕ) :
      gramInv (referenceWord L R x) t (fun e => s e) (lineVector (referenceWord L R x) e)
          (lineVector (referenceWord L R x) f) =
        blockCovariance L R t s e f := hG.2 e f
  unfold masslessIntegrand
  simp only [wordFactors_zero, wordFactorsWithMeans_eq_lineFactors, hA, hcov, ← Finset.prod_filter]
  change ((-1) ^ lineCount (referenceWord L R x) * (gram (L ++ Point.unit :: R) t (fun e =>
      s e)).det ^ (-d / 2) *
    perfectSum (fun (e f : Fin (lineCount (referenceWord L R x))) => blockCovariance L R t s e f)
        (referenceTrace d x L R)) /
      referenceNorm d x = _
  have hg : lineCount (referenceWord L R x) = k := (lineCount_split _ _ _).trans hk.symm
  rw [hg, mul_div_assoc]
  unfold perfectSum
  rw [Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [mul_div_assoc]

/-- The coefficient of a block with one other point as a sum over the pairings of its lines. -/
theorem onePointCoeff_eq_perfectSum (L R : PhotonWord) (x : Point 4) (d : ℝ) (t : Times) (s : ℕ → ℝ)
    {e k : ℕ} (he : e + 1 = L.length) (hk : k = L.length + R.length) :
    onePointCoeff d t (L ++ R) x e s =
      timeProduct t (L ++ R) * ((-1) ^ k * (gram (L ++ Point.unit :: R) t (fun e => s e)).det ^
          (-d / 2) *
        perfectSum (fun (e f : Fin k) => blockCovariance L R t s e f)
          (fun τ => referenceTrace d x L R τ / referenceNorm d x)) := by
  have h := masslessIntegrand_reference L R x d t s hk
  have hit (z : Point 4) : insertPoint z (L ++ R) e = L ++ z :: R := by
    rw [insertPoint, he, insertIdx_length_append]
  have hv (z : Point 4) (F : List (Factor ℝ)) :
      masslessIntegrand (insertPoint z (L ++ R) e) d F ∅ t (fun e => s e) =
        masslessIntegrand (L ++ z :: R) d F ∅ t (fun e => s e) := by
    exact congrArg (fun W : PhotonWord => masslessIntegrand W d F ∅ t (fun e => s e)) (hit z)
  by_cases hu : x = .unit
  · simp only [onePointCoeff, unitCoeff, ite_eq_left hu, hv]
    rw [← h]
    simp only [referenceOuter, referenceNorm, ite_eq_left hu]
    have hw : referenceWord L R x =
        L ++ Point.unit :: R := by unfold referenceWord; rw [ite_eq_left hu]
    exact congrArg (fun W : PhotonWord => timeProduct t (L ++ R) * (masslessIntegrand W d [] ∅ t
        (fun e => s e) / 4)) hw.symm
  · simp only [onePointCoeff, vertexCoeff, ite_eq_right hu, hv]
    rw [← h]
    simp only [referenceOuter, referenceNorm, ite_eq_right hu]
    have hw : referenceWord L R x =
        L ++ Point.external :: R := by unfold referenceWord; rw [ite_eq_right hu]
    exact congrArg (fun W : PhotonWord => timeProduct t (L ++ R) *
        (masslessIntegrand W d [externalFactor] ∅ t (fun e => s e) / -(4 * d))) hw.symm

/-- The product of the photon parameters, the signs and the Gaussian factors of the two parts. -/
theorem factors_mul {d : ℝ} {k m n : ℕ} (hn : n = k + m)
    {ta tb tc ba bb bc qa qb Sa Sb Sc : ℝ} (ht : ta = tb * tc)
    (hdet : ba = bb * bc) (hb : 0 ≤ bb) (hc : 0 ≤ bc) (hq : qa = qb) (hs : Sa = Sb * Sc) :
    ta * (-1) ^ n * (ba ^ (-d / 2) * Real.exp (-qa)) * Sa =
      (tb * ((-1) ^ k * bb ^ (-d / 2) * Sb)) *
        (tc * (-1) ^ m * (bc ^ (-d / 2) * Real.exp (-qb)) * Sc) := by
  rw [ht, hn, hdet, hq, hs, pow_add, Real.mul_rpow hb hc]
  ring

end BlockPoint

open BlockPoint

/-- **A hard block with one other point**: the limit of the integrand is the coefficient of the
block times the limit for the word in which only this point is left of the block. -/
theorem limitIntegrand_block_of_loose :
    ∀ S v, IsClosedCovered v → ∀ bp B bq, hardBlocks S v = bp ++ B :: bq → B.length ≠ 1 →
      ∀ x, loosePoints S B = [x] →
      ∀ d ∈ dimBand, ∀ t ∈ orth Photon, ∀ F pr ki, HasClosedIndices F pr ki v →
      ∀ s : ℕ → ℝ, (∀ e, 0 ≤ s e) →
        let p := bp.flatten.length
        limitIntegrand S v d t F pr ki (fun e => s e) =
          onePointCoeff d t (hardCore S B) x (loosePosition S B) (fun e => s (p + e)) *
            limitIntegrand (S \ photonsOf B) (bp.flatten ++ [x] ++ bq.flatten) d t F pr ki
              (fun e => removeLines p (lineCount B) s e) := by
  intro S v hv bp B bq hblocks hB x hx d hd t ht F pr ki hF s hs
  have hclosedV : IsClosedPrefix S v := by
    intro i _ he
    rcases hv.2.1 i with h | h <;> omega
  have hbd := blocksFrom_boundaries S v [] [] (by simp [IsClosedPrefix, List.count_nil])
    (by simpa using hclosedV) (Or.inl rfl) bp B bq hblocks
  simp only [List.nil_append] at hbd
  have hG' := gaussian_of_block S v hv bp B bq hblocks hB x (Or.inl hx) t ht s hs
  dsimp only at hG'
  have hW' : bp.flatten ++ [x] ++ bq.flatten = bp.flatten ++ x :: bq.flatten := by
    simp [List.append_assoc]
  generalize bp.flatten ++ [x] ++ bq.flatten = reduced at hW' hG' ⊢
  subst reduced
  obtain ⟨⟨hV, hgaps, hv', _, hpn, hln, htime⟩, hdet, hQ, hInB, hCross, hCov, hMean, _⟩ := hG'
  obtain ⟨L, R, hDecomp, hsoft, hhard⟩ := exists_split_of_loosePoints hx
  have hL : L ≠ [] := by
    intro hL
    rw [hL, List.nil_append] at hDecomp
    obtain ⟨y, D, hD, hy⟩ := hbd.2.2.resolve_left hB
    have he : y = x := (List.cons.inj (hD.symm.trans hDecomp)).1
    exact hsoft (he ▸ hy)
  subst v
  subst B
  obtain ⟨hcore, hplace, hbare⟩ := hardCore_split hsoft hhard hL
  generalize unitBlock S (L ++ x :: R) = internal at hbare hdet hInB
  subst internal
  obtain ⟨hc, hcard⟩ := lineCount_of_one_loose hsoft hhard hv hbd.1 hbd.2.1
  have hphot : ∀ z ∈ L ++ R, ∃ i : Photon, z = .photon i := by
    intro z hz
    obtain ⟨i, _, hh⟩ := hhard z hz
    exact ⟨i, hh⟩
  have hd0 : d ≠ 0 := by have hd4 : 4 ≤ d := hd.1; linarith
  let P := bp.flatten
  let Q := bq.flatten
  let W := P ++ (L ++ x :: R) ++ Q
  let W' := P ++ x :: Q
  let k := lineCount (L ++ x :: R)
  let p := P.length
  let S' := S \ photonsOf (L ++ x :: R)
  let r := removeLines p k s
  let u : ℕ → ℝ := fun e => s (p + e)
  have hn : lineCount W = k + lineCount W' := hgaps
  have hp : p ≤ lineCount W' := by rw [lineCount_split]; exact Nat.le_add_right _ _
  have hr (j : ℕ) : 0 ≤ r j := by unfold r removeLines; split <;> exact hs _
  let E := lineSplitEquiv p hp hn
  let K (e f : Fin (lineCount W)) := innerPairing S W t (fun e => s e) e f
  let O (e f : Fin (lineCount W)) := outerPairing S W t (fun e => s e) e f
  let K' (e f : Fin (lineCount W')) := innerPairing S' W' t (fun e => r e) e f
  let O' (e f : Fin (lineCount W')) := outerPairing S' W' t (fun e => r e) e f
  let KB (e f : Fin k) := blockCovariance L R t u e f
  let M := leadingMean S W t (fun e => s e)
  let M' := leadingMean S' W' t (fun e => r e)
  let T (σ : Equiv.Perm (Fin (lineCount W))) := wordTrace d traceForm 1 (F ++ wordFactorsWithMeans W
      pr ki M σ)
  let T' (σ' : Equiv.Perm (Fin (lineCount W'))) := wordTrace d traceForm 1 (F ++
      wordFactorsWithMeans W' pr ki M' σ')
  let TB (τ : Equiv.Perm (Fin k)) := referenceTrace d x L R τ / referenceNorm d x
  have hcross (e : Fin k) (f : Fin (lineCount W')) :
      K (innerLine E e) (outerLine E f) = 0 ∧ K (outerLine E f) (innerLine E e) = 0 :=
    hCross e e.isLt f f.isLt
  have hKB (e f : Fin k) : K (innerLine E e) (innerLine E f) = KB e f := by
    change innerPairing S W t (fun e => s e) (p + e) (p + f) = KB e f
    exact hInB e e.isLt f f.isLt
  have houter (e f : Fin (lineCount W')) :
      K (outerLine E e) (outerLine E f) = K' e f ∧ O (outerLine E e) (outerLine E f) = O' e f :=
    hCov e e.isLt f f.isLt
  have hbound : ∀ σ' ∈ pairings (lineCount W'), ∀ J' ⊆ firstLines σ',
      (∀ e ∈ J', K' e (σ' e) ≠ 0) → J'.card + hardPhotonCount S' W' ≤ hardLineCount S' W' := by
    intro σ' hσ' J' hJ' hNZ
    exact (card_innerPairs_le S' W' hv' t ht (fun e => r e) (fun e => hr e) σ' hσ' J' hJ' hNZ).1
  have hTrace : ∀ τ ∈ pairingsOff k ∅, ∀ σ' ∈ pairings (lineCount W'),
      T (joinPairings E τ σ') = TB τ * T' σ' := by
    intro τ hτ σ' hσ'
    exact wordTrace_joinPairings hd0 P L R Q x pr ki F M M' (lineCount_split L R x) hn hF hphot hc
      hMean τ σ' hτ hσ' hp
  have hsplit :
      pairingSum (hardPhotonCount S W) (hardLineCount S W) K O T =
        perfectSum KB TB * pairingSum (hardPhotonCount S' W') (hardLineCount S' W') K' O' T' :=
    pairingSum_join (E := E) (innerLine_strictMono p hp hn) (outerLine_strictMono p hp hn)
      hcard (by simpa only [hcore] using hpn) hln K O K' O' KB hcross hKB
      (fun e f => (houter e f).1) (fun e f => (houter e f).2) hbound T T' TB hTrace
  have hdet' : (leadingGram S W t (fun e => s e)).det =
      (gram (L ++ Point.unit :: R) t (fun e => u e)).det * (leadingGram S' W' t (fun e =>
          r e)).det := hdet
  have hdetB := (gram_posDef (L ++ Point.unit :: R) ht (s := fun e => u e) fun e => hs _).det_pos
  have hdetO :=
    (leadingGram_posDef (S := S') (v := W') ht (s := fun e => r e) fun e => hr _).det_pos
  have hOne :
      onePointCoeff d t (hardCore S (L ++ x :: R)) x (loosePosition S (L ++ x :: R)) u =
        timeProduct t (L ++ R) * ((-1) ^ k *
        (gram (L ++ Point.unit :: R) t (fun e => u e)).det ^ (-d / 2) * perfectSum KB TB) := by
    rw [hcore]
    exact onePointCoeff_eq_perfectSum L R x d t u hplace (lineCount_split L R x)
  change limitIntegrand S W d t F pr ki (fun e => s e) =
    onePointCoeff d t (hardCore S (L ++ x :: R)) x (loosePosition S (L ++ x :: R)) u *
      limitIntegrand S' W' d t F pr ki (fun e => r e)
  rw [hOne, limitIntegrand_eq_pairingSum, limitIntegrand_eq_pairingSum]
  exact factors_mul hn (by simpa only [hcore] using htime) hdet' hdetB.le hdetO.le hQ hsplit

end

end QED.FourLoop.GroupV.Word

end
