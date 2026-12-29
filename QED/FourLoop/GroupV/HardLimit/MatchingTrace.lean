/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.MatchingSum

/-!
# A hard block without loose points, 3: the trace of the block, and the word with two unit points

* `scalarCoeff_eq_sum_traces`, `vectorPart_eq_sum_traces`: the numbers of the block by traces of its
  factors before and after the open line (`factorsAround`).
* `traceIn_block`: **the block in the trace of a word** leaves the trace without the block times one
  number, and the slashed momentum of the open line times the other number.
* `sum_matchings_eq_sum_charts`: the sum over the matchings of the word is a sum over the open line,
  the matchings in the block, and the matchings of the word with two unit points.
* `limitIntegrand_doubled`, `traceIn_skip_new_line`: the limit of the word with two unit points as a
  sum over these matchings, and its terms in which the new line has no factor.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF countF_append countF_idx
  countF_vec Factor.sub Letter.sub rename wordTrace_rename)
open QED.FourLoop.ProperTime (pairings)
open scoped Classical Matrix

namespace QED.FourLoop.GroupV.Word.Matching

noncomputable section

/-- `P`, a unit point, `Q`. This is the term `P ++ [.unit] ++ Q`, which elaborates slowly if it is
written out. -/
local notation:65 P:65 " ++₁ " Q:66 => HAppend.hAppend (HAppend.hAppend P [Point.unit]) Q

/-- `P`, two unit points, `Q`. -/
local notation:65 P:65 " ++₂ " Q:66 =>
  HAppend.hAppend (HAppend.hAppend P [Point.unit, Point.unit]) Q

/-! ### A change of the indices -/

/-- An embedding of the lines maps partners to partners. -/
theorem partner_map {α β : Type*} (f : α ↪ β) (E : Finset (Sym2 α))
    (hE : IsMatching E) (a : α) : partner (E.map f.sym2Map) (f a) = f (partner E a) := by
  have hM := (isMatching_map f E).mpr hE
  by_cases ha : partner E a = a
  · rw [ha, partner_eq_self_iff hM, matchedLines_map]
    intro h
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp h
    obtain rfl := f.injective he
    exact (partner_eq_self_iff hE _).mp ha hb
  · have he := (mem_iff_partner hE a (partner E a)).mpr ⟨rfl, Ne.symm ha⟩
    apply partner_of_mem hM
    exact Finset.mem_map.mpr ⟨s(a, partner E a), he, rfl⟩

/-- More edges that do not meet a line do not change its partner. -/
theorem partner_union_left {α : Type*} [DecidableEq α] {U V : Finset (Sym2 α)}
    (hU : IsMatching U) (hUV : IsMatching (U ∪ V)) (a : α) (ha : a ∉ matchedLines V) :
    partner (U ∪ V) a = partner U a := by
  by_cases h : partner U a = a
  · rw [h, partner_eq_self_iff hUV]
    intro hx
    obtain ⟨b, hb⟩ := mem_matchedLines.mp hx
    rcases Finset.mem_union.mp hb with hu | hv
    · exact (partner_eq_self_iff hU a).mp h (mem_matchedLines.mpr ⟨b, hu⟩)
    · exact ha (mem_matchedLines.mpr ⟨b, hv⟩)
  · apply partner_of_mem hUV
    exact Finset.mem_union_left _ ((mem_iff_partner hU _ _).mpr ⟨rfl, Ne.symm h⟩)

/-- A map of the factors that fixes the factors of the points acts on the factors of the lines. -/
theorem map_factorsWithLines (pr ki : Letter ℝ) (ρ : Factor ℝ → Factor ℝ)
    (f : ℕ → List (Factor ℝ)) (j : ℕ) (v : PhotonWord)
    (h : ∀ x ∈ v, (pointFactors pr ki x).map ρ = pointFactors pr ki x) :
    (factorsWithLines pr ki f j v).map ρ = factorsWithLines pr ki (fun k => (f k).map ρ) j v := by
  induction v generalizing j with
  | nil => rfl
  | cons x v ih =>
    simp only [factorsWithLines_cons, List.map_append, h x List.mem_cons_self]
    rw [ih (j + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A change of the indices from 6 on does not change factors that use only the first six indices.
-/
private theorem map_rename_of_low (ρ : ℕ → ℕ) (hρ : ∀ q < 6, ρ q = q)
    (l : List (Factor ℝ)) (hl : ∀ q, 6 ≤ q → countF q l = 0) :
    l.map (Factor.sub (rename ρ)) = l := by
  have hx (x : Factor ℝ) (hx : x ∈ l) : Factor.sub (rename ρ) x = x := by
    cases x with
    | prop u => rfl
    | site z =>
      cases z with
      | vec u => rfl
      | idx q =>
        have hq : q < 6 := by
          by_contra hn
          have hn' : 6 ≤ q := Nat.le_of_not_gt hn
          have hcount := hl q hn'
          unfold countF at hcount
          have hp := List.countP_eq_zero.mp hcount
          have hh := hp _ hx
          simp at hh
        simp [Factor.sub, Letter.sub, rename, hρ q hq]
  calc
    _ = l.map id := List.map_congr_left hx
    _ = l := List.map_id _

/-- Such a change does not change the factors of a point. -/
theorem map_rename_pointFactors (ρ : ℕ → ℕ) (hρ : ∀ q < 6, ρ q = q) (pr ki : Letter ℝ)
    (hpr : ∀ q, 6 ≤ q → pr ≠ .idx q) (hki : ∀ q, 6 ≤ q → ki ≠ .idx q) (x : Point 4) :
    (pointFactors pr ki x).map (Factor.sub (rename ρ)) = pointFactors pr ki x := by
  have h (a : Letter ℝ) (ha : ∀ q, 6 ≤ q → a ≠ .idx q) :
      Letter.sub (rename ρ) a = a := by
    cases a with
    | vec u => rfl
    | idx q =>
      exact congrArg Letter.idx (hρ q (by by_contra hn; exact ha q (Nat.le_of_not_gt hn) rfl))
  cases x with
  | photon i =>
    have hi : i.val < 4 := i.isLt
    simp [pointFactors, Factor.sub, Letter.sub, rename, hρ (2 + i.val) (by omega)]
  | unit => rfl
  | external => simp [pointFactors, Factor.sub, h pr hpr]
  | transfer => simp [pointFactors, Factor.sub, h ki hki]

/-- **The trace does not depend on the indices of the edges**, as long as they are different and at
least 6. -/
theorem traceIn_change_indices (v : PhotonWord) (E : Finset (Sym2 (Fin (lineCount v))))
    (hE : IsMatching E) (l n : Sym2 (Fin (lineCount v)) → ℕ)
    (hl : Set.InjOn l E) (hn : Set.InjOn n E)
    (hl6 : ∀ u ∈ E, 6 ≤ l u) (hn6 : ∀ u ∈ E, 6 ≤ n u)
    (d : ℝ) (m : ℕ → ℝ) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (hF : HasClosedIndices F pr ki v) :
    traceIn d (F ++ matchedWordFactors v E l m pr ki) =
        traceIn d (F ++ matchedWordFactors v E n m pr ki) := by
  obtain ⟨ρ, hρ, hsmall, hname⟩ := exists_rename E l n hl hn hl6 hn6
  have hMF : F.map (Factor.sub (rename ρ)) = F :=
    map_rename_of_low ρ hsmall F (fun q hq => (hF.1 q (by omega)).1)
  have hsite (x : Point 4) : (pointFactors pr ki x).map (Factor.sub (rename ρ)) =
      pointFactors pr ki x :=
    map_rename_pointFactors ρ hsmall pr ki (fun q hq => (hF.1 q (by omega)).2.1)
      (fun q hq => (hF.1 q (by omega)).2.2) x
  have hLine (a : Fin (lineCount v)) :
      Factor.sub (rename ρ) (matchedLineFactor E l m a) = matchedLineFactor E n m a := by
    by_cases hfix : partner E a = a
    · simp [matchedLineFactor, hfix, Factor.sub]
    · have hmem := (mem_iff_partner hE a (partner E a)).mpr ⟨rfl, Ne.symm hfix⟩
      simp [matchedLineFactor, hfix, Factor.sub, Letter.sub, rename, hname _ hmem]
  have hW :
      (matchedWordFactors v E l m pr ki).map (Factor.sub (rename ρ)) =
        matchedWordFactors v E n m pr ki := by
    unfold matchedWordFactors
    rw [map_factorsWithLines pr ki _ _ _ _ (fun x _ => hsite x)]
    refine factorsWithLines_congr pr ki _ _ 0 v fun j _ _ => ?_
    by_cases hj : j < lineCount v <;> simp [hj, hLine]
  have h := wordTrace_rename d 1 traceForm hρ (F ++ matchedWordFactors v E l m pr ki)
  rw [List.map_append, hMF, hW] at h
  exact h.symm

/-- The indices of the images of the edges under an embedding. -/
def liftIndex {α β : Type*} (f : α ↪ β) (l : α → ℕ) (b : β) : ℕ :=
  if h : ∃ a, f a = b then l h.choose else 6

/-- The image of an edge has the index of the edge. -/
theorem liftIndex_apply {α β : Type*} (f : α ↪ β) (l : α → ℕ) (a : α) :
    liftIndex f l (f a) = l a := by
  have h : ∃ x, f x = f a := ⟨a, rfl⟩
  rw [liftIndex, dite_eq_left h, f.injective h.choose_spec]

/-- The indices of the images are again different and at least 6. -/
theorem liftIndex_injOn {α β : Type*} (f : α ↪ β) (l : α → ℕ) (E : Finset α)
    (hl : Set.InjOn l E) (h6 : ∀ a ∈ E, 6 ≤ l a) :
    Set.InjOn (liftIndex f l) (E.map f) ∧ ∀ a ∈ E.map f, 6 ≤ liftIndex f l a := by
  constructor
  · intro a ha b hb h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    rw [liftIndex_apply, liftIndex_apply] at h
    rw [hl hx hy h]
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    rw [liftIndex_apply]
    exact h6 x hx

/-! ### The factors of the block around the open line -/

/-- The factor of line `i` of the block if all means are zero, as a list; it is empty if there is no
line `i`. -/
def masslessLineFactor (B : PhotonWord) (E : Finset (Sym2 (Fin (lineCount B))))
    (label : Sym2 (Fin (lineCount B)) → ℕ) (i : ℕ) : List (Factor ℝ) :=
  if h : i < lineCount B then [matchedLineFactor E label (fun _ => 0) ⟨i, h⟩] else []

/-- The factors after line `e` of the block, and those before it, if all means are zero. -/
def factorsAround (B : PhotonWord) (E : Finset (Sym2 (Fin (lineCount B))))
    (name : Sym2 (Fin (lineCount B)) → ℕ) (e : Fin (lineCount B)) :
    List (Factor ℝ) × List (Factor ℝ) :=
  let p := e.val + 1
  (factorsWithLines (.idx 0) (.idx 1) (masslessLineFactor B E name) p (B.drop p),
    factorsWithLines (.idx 0) (.idx 1)
      (fun i => if i < e.val then masslessLineFactor B E name i else []) 0 (B.take p))

/-- If line `e` is open and all means are zero, the factors of the block are those after `e`, a
factor `1`, and those before `e`. -/
private theorem matchedWordFactors_eq_around (B : PhotonWord)
    (E : Finset (Sym2 (Fin (lineCount B)))) (name : Sym2 (Fin (lineCount B)) → ℕ)
    (e : Fin (lineCount B)) (h : partner E e = e) :
    matchedWordFactors B E name (fun _ => 0) (.idx 0) (.idx 1) =
      (factorsAround B E name e).1 ++ .prop 0 :: (factorsAround B E name e).2 := by
  let p := e.val + 1
  have hp : p ≤ B.length := by have := e.isLt; unfold p lineCount at *; omega
  have hP : (B.take p).length = p := List.length_take_of_le hp
  have hPne : B.take p ≠ [] := by
    intro hnil
    simp only [hnil, List.length_nil] at hP
    unfold p at hP
    omega
  have hgap : lineCount (B.take p) = e.val := by simp [lineCount, hP, p]
  have hh := factorsWithLines_split (.idx 0) (.idx 1) (masslessLineFactor B E name) 0 (B.take p)
      (B.drop p) hPne
  rw [List.take_append_drop, hP, hgap] at hh
  have hf : masslessLineFactor B E name e = [.prop 0] := by
    simp only [masslessLineFactor, dite_eq_left e.isLt, matchedLineFactor, ite_eq_left h]
  simp only [Nat.zero_add, hf, List.append_assoc, List.singleton_append] at hh
  change factorsWithLines (.idx 0) (.idx 1) (masslessLineFactor B E name) 0 B = _
  simpa only [factorsAround, p] using hh

/-- In the factors around the open line every index occurs twice. -/
private theorem pairedF_factorsAround (B : PhotonWord) (E : Finset (Sym2 (Fin (lineCount B))))
    (hE : IsMatching E) (name : Sym2 (Fin (lineCount B)) → ℕ) (hi : Set.InjOn name E)
    (hn : ∀ u ∈ E, 6 ≤ name u) (e : Fin (lineCount B)) (he : partner E e = e)
    (hBare : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hcount : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) :
    PairedF ((factorsAround B E name e).1 ++ (factorsAround B E name e).2) := by
  have hF : HasClosedIndices [] (.idx 0) (.idx 1) B := by
    refine ⟨fun q hq => ?_, ?_⟩
    · simp [show 0 ≠ q by omega, show 1 ≠ q by omega]
    · exact pairedF_photon_points B hBare hcount _ _
  have h := pairedF_matchedWordFactors B E hE name hi hn (fun _ => 0) (.idx 0) (.idx 1) [] hF
  rw [List.nil_append, matchedWordFactors_eq_around B E name e he] at h
  intro q
  simpa only [countF_append, QED.DimReg.FormalTrace.countF_prop] using h q

/-- In the block with the external vertex in line `e` the old lines keep their factors. -/
private theorem masslessLineFactor_external_old (B : PhotonWord)
    (E : Finset (Sym2 (Fin (lineCount B)))) (hE : IsMatching E)
    (name : Sym2 (Fin (lineCount B)) → ℕ) (e : Fin (lineCount B)) (f : ℕ) :
    let W := insertPoint .external B e
    let p := e.val + 1
    let i := outerLine p
      (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
    masslessLineFactor W (E.map i.sym2Map) (liftIndex i.sym2Map name) (lineAfterInsert p 1 f) =
        masslessLineFactor B E name f := by
  let W := insertPoint .external B e
  let p := e.val + 1
  let i := outerLine (k := 1) (m := lineCount B) p
    (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
  change masslessLineFactor W (E.map i.sym2Map) (liftIndex i.sym2Map name) (lineAfterInsert p 1 f) =
      masslessLineFactor B E name f
  by_cases hf : f < lineCount B
  · have hh : lineAfterInsert p 1 f < lineCount W := by
      rw [lineCount_insert_external]; exact lineAfterInsert_lt p _ f hf
    rw [masslessLineFactor, masslessLineFactor, dite_eq_left hh, dite_eq_left hf]
    let a : Fin (lineCount B) := ⟨f, hf⟩
    change [matchedLineFactor (E.map i.sym2Map) (liftIndex i.sym2Map name) (fun _ => 0) (i a)] =
      [matchedLineFactor E name (fun _ => 0) a]
    simp only [matchedLineFactor, partner_map i E hE, i.injective.eq_iff]
    by_cases h : partner E a = a
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h]
      have hh' : s(i a, i (partner E a)) = i.sym2Map s(a, partner E a) := rfl
      rw [hh', liftIndex_apply]
  · have hh : ¬ lineAfterInsert p 1 f < lineCount W := by
      rw [lineCount_insert_external, lineAfterInsert,
          ite_eq_right (show ¬ f < p by have := e.isLt; omega)]
      omega
    simp only [masslessLineFactor, dite_eq_right hh, dite_eq_right hf]

/-- The line after the external vertex is open. -/
private theorem masslessLineFactor_external_new (B : PhotonWord)
    (E : Finset (Sym2 (Fin (lineCount B)))) (hE : IsMatching E)
    (name : Sym2 (Fin (lineCount B)) → ℕ) (e : Fin (lineCount B)) :
    let W := insertPoint .external B e
    let p := e.val + 1
    let i := outerLine p
      (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
    masslessLineFactor W (E.map i.sym2Map) (liftIndex i.sym2Map name) p = [.prop 0] := by
  let W := insertPoint .external B e
  let p := e.val + 1
  let i := outerLine (k := 1) (m := lineCount B) p
    (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
  have hp : p ≤ lineCount B := e.isLt
  have hWp : p < lineCount W := by rw [lineCount_insert_external]; omega
  let a : Fin (lineCount W) := ⟨p, hWp⟩
  have ha : a ∉ matchedLines (E.map i.sym2Map) := by
    rw [matchedLines_map]
    intro hm
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hm
    have hi : a ∈ Set.range i := ⟨b, hb⟩
    obtain h | h := (mem_range_outerLine p hp _ a).mp hi
    · change p < p at h
      omega
    · change p + 1 ≤ p at h
      omega
  have hfix := (partner_eq_self_iff ((isMatching_map i E).mpr hE) a).mpr ha
  change masslessLineFactor W (E.map i.sym2Map) (liftIndex i.sym2Map name) p = [.prop 0]
  rw [masslessLineFactor, dite_eq_left hWp]
  change [matchedLineFactor (E.map i.sym2Map) (liftIndex i.sym2Map name) (fun _ => 0) a] = _
  simp only [matchedLineFactor, ite_eq_left hfix]

/-- The factors of the block with the external vertex in its open line. -/
private theorem matchedWordFactors_external (B : PhotonWord) (E : Finset (Sym2 (Fin (lineCount B))))
    (hE : IsMatching E) (name : Sym2 (Fin (lineCount B)) → ℕ) (e : Fin (lineCount B))
    (he : partner E e = e) :
    let W := insertPoint .external B e
    let p := e.val + 1
    let i := outerLine p
      (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
    matchedWordFactors W (E.map i.sym2Map) (liftIndex i.sym2Map name) (fun _ => 0) (.idx 0)
        (.idx 1) =
      (factorsAround B E name e).1 ++ .prop 0 :: externalFactor :: .prop 0 ::
        (factorsAround B E name e).2 := by
  let W := insertPoint .external B e
  let p := e.val + 1
  let i := outerLine (k := 1) (m := lineCount B) p
    (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
  let P := B.take p
  let Q := B.drop p
  let f := masslessLineFactor B E name
  let g := masslessLineFactor W (E.map i.sym2Map) (liftIndex i.sym2Map name)
  have hp : p ≤ B.length := by have := e.isLt; unfold p lineCount at *; omega
  have hP : P.length = p := List.length_take_of_le hp
  have hpG : lineCount P = e.val := by simp [lineCount, hP, p]
  have hPne : P ≠ [] := by
    intro hnil
    simp only [hnil, List.length_nil] at hP
    unfold p at hP
    omega
  have hW : W = P ++ .external :: Q := insertPoint_external_eq B e
  have hS (j : ℕ) : g (lineAfterInsert P.length 1 j) = f j := by
    rw [hP]
    exact masslessLineFactor_external_old B E hE name e j
  have hg : g P.length = [.prop 0] := by
    rw [hP]; exact masslessLineFactor_external_new B E hE name e
  have hf : f e = [.prop 0] := by simp [f, masslessLineFactor, e.isLt, matchedLineFactor, he]
  change factorsWithLines (.idx 0) (.idx 1) g 0 W = _
  calc
    _ = factorsWithLines (.idx 0) (.idx 1) g 0 (P ++ .external :: Q) :=
      congrArg (factorsWithLines (.idx 0) (.idx 1) g 0) hW
    _ = _ := by
      rw [factorsWithLines_insert (.idx 0) (.idx 1) f g P Q .external (fun j _ => hS j),
        factorsWithLines_last (.idx 0) (.idx 1) f 0 P hPne, hpG, Nat.zero_add, hg, hP, hf]
      simp [pointFactors, externalFactor, factorsAround, P, Q, f, p, List.append_assoc]

/-- The block with the external vertex has closed indices, together with one more external factor.
-/
theorem hasClosedIndices_external (B : PhotonWord) (e : Fin (lineCount B))
    (hBare : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hcount : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) :
    HasClosedIndices [externalFactor] (.idx 0) (.idx 1) (insertPoint .external B e) := by
  refine ⟨fun q hq => ?_, fun q => ?_⟩
  · simp [externalFactor, countF_idx, show 0 ≠ q by omega, show 1 ≠ q by omega]
  · let p := e.val + 1
    let P := B.take p
    let Q := B.drop p
    have hW : insertPoint .external B e = P ++ .external :: Q := insertPoint_external_eq B e
    have hB : P ++ Q = B := List.take_append_drop p B
    have hc : countF q (B.flatMap (pointFactors (.idx 0) (.idx 1))) =
        countF q (P.flatMap (pointFactors (.idx 0) (.idx 1))) +
          countF q (Q.flatMap (pointFactors (.idx 0) (.idx 1))) := by
      symm
      rw [← countF_append, ← List.flatMap_append, hB]
    have hCnt : countF q ([externalFactor] ++ (insertPoint .external B e).flatMap
        (pointFactors (.idx 0) (.idx 1))) =
        countF q (B.flatMap (pointFactors (.idx 0) (.idx 1))) + (if 0 = q then 2 else 0) := by
      rw [hW, List.flatMap_append, List.flatMap_cons]
      rw [show pointFactors (n := 4) (.idx 0) (.idx 1) .external = [externalFactor] from rfl]
      simp only [countF_append, externalFactor, QED.DimReg.FormalTrace.countF_idx,
        QED.DimReg.FormalTrace.countF_nil, Nat.zero_add, hc]
      split <;> omega
    rw [hCnt]
    by_cases hq : 0 = q
    · subst q
      have h0 : countF 0 (B.flatMap (pointFactors (.idx 0) (.idx 1))) = 0 := by
        rw [countF_pointFactors_of_photons B hBare]
        simp
      simp [h0]
    · simpa [hq] using pairedF_photon_points B hBare hcount (.idx 0) (.idx 1) q

/-- The trace of the block with the external vertex in its open line, by the factors around this
line. -/
theorem traceIn_external (B : PhotonWord) (E : Finset (Sym2 (Fin (lineCount B))))
    (hE : IsMatching E) (name : Sym2 (Fin (lineCount B)) → ℕ) (hi : Set.InjOn name E)
    (hn : ∀ u ∈ E, 6 ≤ name u) (e : Fin (lineCount B)) (he : partner E e = e) (d : ℝ)
    (hBare : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hcount : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) :
    let W := insertPoint .external B e
    let p := e.val + 1
    let i := outerLine p
      (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
    traceIn d ([externalFactor] ++ matchedWordFactors W (E.map i.sym2Map) pairIndex (fun _ => 0)
        (.idx 0) (.idx 1)) =
      traceIn d ([externalFactor] ++ (factorsAround B E name e).1 ++ externalFactor ::
          (factorsAround B E name e).2) := by
  let W := insertPoint .external B e
  let p := e.val + 1
  let i := outerLine (k := 1) (m := lineCount B) p
    (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
  let l := (factorsAround B E name e).1
  let r := (factorsAround B E name e).2
  have hF : HasClosedIndices [externalFactor] (.idx 0) (.idx 1) W :=
      hasClosedIndices_external B e hBare hcount
  have hv := (isMatching_map i E).mpr hE
  obtain ⟨hi', hn'⟩ := liftIndex_injOn i.sym2Map name E hi hn
  have ht := traceIn_change_indices W _ hv pairIndex (liftIndex i.sym2Map name)
    (pairIndex_injOn hv) hi' (fun _ _ => Nat.le_add_right _ _) hn' d (fun _ => 0) [externalFactor] _
      _ hF
  have hq := pairedF_matchedWordFactors W (E.map i.sym2Map) hv (liftIndex i.sym2Map name) hi' hn'
    (fun _ => 0) (.idx 0) (.idx 1) [externalFactor] hF
  have hs : matchedWordFactors W (E.map i.sym2Map) (liftIndex i.sym2Map name) (fun _ => 0) (.idx 0)
      (.idx 1) =
      l ++ .prop 0 :: externalFactor :: .prop 0 :: r := matchedWordFactors_external B E hE name e he
  rw [hs] at ht hq
  have hq' : PairedF (([externalFactor] ++ l) ++ externalFactor :: .prop 0 :: r) := by
    intro q
    simpa only [List.append_assoc, countF_append, QED.DimReg.FormalTrace.countF_prop] using hq q
  have hq'' : PairedF (([externalFactor] ++ l ++ [externalFactor]) ++ r) := by
    intro q
    simpa only [List.append_assoc, List.singleton_append, countF_append, externalFactor,
      QED.DimReg.FormalTrace.countF_idx, QED.DimReg.FormalTrace.countF_prop] using hq' q
  have hleft := traceIn_prop_zero d ([externalFactor] ++ l) (externalFactor :: .prop 0 :: r) hq'
  have hright := traceIn_prop_zero d ([externalFactor] ++ l ++ [externalFactor]) r hq''
  change _ = traceIn d ([externalFactor] ++ l ++ externalFactor :: r)
  rw [ht]
  exact hleft.trans (by simpa only [List.append_assoc, List.singleton_append] using hright)

/-- If the points and the lines have only indices from 2 on, so does the word. -/
private theorem exists_index_of_mem_factorsWithLines (pr ki : Letter ℝ) (f : ℕ → List (Factor ℝ))
    (p : ℕ) (v : PhotonWord)
    (hV : ∀ x ∈ v, ∀ z ∈ pointFactors pr ki x, ∃ q, 2 ≤ q ∧ z = .site (.idx q))
    (hf : ∀ j, p ≤ j → j < p + v.length → ∀ z ∈ f j, ∃ q, 2 ≤ q ∧ z = .site (.idx q)) :
    ∀ z ∈ factorsWithLines pr ki f p v, ∃ q, 2 ≤ q ∧ z = .site (.idx q) := by
  induction v generalizing p with
  | nil => simp
  | cons x v ih =>
    intro z hz
    simp only [factorsWithLines_cons, List.append_assoc, List.mem_append] at hz
    rcases hz with hz | hz | hz
    · refine ih (p + 1) (fun y hy => hV y (List.mem_cons_of_mem _ hy)) ?_ z hz
      intro j hlo hhi
      apply hf j (by omega)
      simp only [List.length_cons]
      omega
    · exact hf p (le_refl _) (by simp) z hz
    · exact hV x List.mem_cons_self z hz

/-- The factors around the open line are matrices with indices from 2 on. -/
private theorem exists_index_of_mem_factorsAround (B : PhotonWord)
    (E : Finset (Sym2 (Fin (lineCount B)))) (hE : IsMatching E)
    (name : Sym2 (Fin (lineCount B)) → ℕ) (hn : ∀ u ∈ E, 6 ≤ name u) (e : Fin (lineCount B))
    (he : ∀ a, a ∉ matchedLines E ↔ a = e) (hBare : ∀ x ∈ B, ∃ i : Photon, x = .photon i) :
    ∀ z ∈ (factorsAround B E name e).1 ++ (factorsAround B E name e).2,
      ∃ q, 2 ≤ q ∧ z = .site (.idx q) := by
  have hsite (x : Point 4) (hx : x ∈ B) (z : Factor ℝ) (hz : z ∈ pointFactors (.idx 0) (.idx 1) x) :
      ∃ q, 2 ≤ q ∧ z = .site (.idx q) := by
    obtain ⟨i, rfl⟩ := hBare x hx
    exact ⟨2 + i.val, Nat.le_add_right _ _, List.mem_singleton.mp hz⟩
  have hgap (j : ℕ) (hj : j ≠ e.val) (z : Factor ℝ) (hz : z ∈ masslessLineFactor B E name j) :
      ∃ q, 2 ≤ q ∧ z = .site (.idx q) := by
    unfold masslessLineFactor at hz
    split at hz
    · rename_i h
      let a : Fin (lineCount B) := ⟨j, h⟩
      have hf : partner E a ≠ a := by
        intro hm
        have hfix := (he a).mp ((partner_eq_self_iff hE a).mp hm)
        exact hj (congrArg Fin.val hfix)
      have hmem := (mem_iff_partner hE a (partner E a)).mpr ⟨rfl, Ne.symm hf⟩
      change z ∈ [matchedLineFactor E name (fun _ => 0) a] at hz
      rw [matchedLineFactor, ite_eq_right hf] at hz
      exact ⟨_, (by decide : 2 ≤ 6).trans (hn _ hmem), List.mem_singleton.mp hz⟩
    · simp at hz
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact exists_index_of_mem_factorsWithLines _ _ _ _ _
        (fun x hx => hsite x (List.mem_of_mem_drop hx))
      (fun j hj _ => hgap j (by omega)) z hz
  · change z ∈ factorsWithLines (.idx 0) (.idx 1)
      (fun j => if j < e.val then masslessLineFactor B E name j else []) 0
        (B.take (e.val + 1)) at hz
    refine exists_index_of_mem_factorsWithLines _ _ _ _ _
        (fun x hx => hsite x (List.mem_of_mem_take hx)) ?_ z hz
    intro j _ _ y hy
    split at hy
    · rename_i hj
      exact hgap j (Nat.ne_of_lt hj) y hy
    · simp at hy

/-- If a trace is paired and the pieces `l`, `r` are paired among themselves, the rest is paired and
does not use their indices. -/
private theorem pairedF_outside (l r a z b : List (Factor ℝ))
    (hl : PairedF (l ++ r)) (h : PairedF (a ++ l ++ z ++ r ++ b)) :
    PairedF (a ++ z ++ b) ∧
      ∀ q, countF q (l ++ r) ≠ 0 → countF q (a ++ z ++ b) = 0 := by
  have hadd (q : ℕ) : countF q (a ++ l ++ z ++ r ++ b) =
      countF q (l ++ r) + countF q (a ++ z ++ b) := by
    simp only [countF_append]
    omega
  constructor
  · intro q
    have ht := h q
    rw [hadd] at ht
    rcases hl q with hs | hs <;> (rcases ht with ht | ht) <;> omega
  · intro q hq
    have ht := h q
    rw [hadd] at ht
    have hs := (hl q).resolve_left hq
    rcases ht with ht | ht <;> omega

/-- The trace of the block with an open line and all means zero, by the factors around this line. -/
theorem traceIn_massless (B : PhotonWord) (E : Finset (Sym2 (Fin (lineCount B))))
    (hE : IsMatching E) (name : Sym2 (Fin (lineCount B)) → ℕ) (hi : Set.InjOn name E)
    (hn : ∀ u ∈ E, 6 ≤ name u) (e : Fin (lineCount B)) (he : partner E e = e) (d : ℝ)
    (hBare : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hcount : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) :
    traceIn d (matchedWordFactors B E pairIndex (fun _ => 0) (.idx 0) (.idx 1)) =
      traceIn d ((factorsAround B E name e).1 ++ (factorsAround B E name e).2) := by
  have hF : HasClosedIndices [] (.idx 0) (.idx 1) B := by
    refine ⟨fun q hq => ?_, ?_⟩
    · simp [show 0 ≠ q by omega, show 1 ≠ q by omega]
    · exact pairedF_photon_points B hBare hcount _ _
  have hrename := traceIn_change_indices B E hE pairIndex name
    (pairIndex_injOn hE) hi (fun _ _ => Nat.le_add_right _ _) hn d (fun _ => 0) [] _ _ hF
  simp only [List.nil_append] at hrename
  rw [hrename, matchedWordFactors_eq_around B E name e he]
  exact traceIn_prop_zero d _ _ (pairedF_factorsAround B E hE name hi hn e he hBare hcount)

/-- Only the factors of the lines matter, not their numbers. -/
private theorem factorsWithLines_reindex (pr ki : Letter ℝ) (f g : ℕ → List (Factor ℝ))
    (p q : ℕ) (v : PhotonWord) (h : ∀ j < v.length, f (p + j) = g (q + j)) :
    factorsWithLines pr ki f p v = factorsWithLines pr ki g q v := by
  unfold factorsWithLines
  congr 2
  apply congrArg List.ofFn
  funext j
  rw [h j j.isLt]

/-- The factors of the block with the factor `w` at its open line. -/
theorem factorsWithLines_eq_around (B : PhotonWord) (E : Finset (Sym2 (Fin (lineCount B))))
    (name : Sym2 (Fin (lineCount B)) → ℕ) (e : Fin (lineCount B)) (p : ℕ)
    (f : ℕ → List (Factor ℝ)) (w : Factor ℝ)
    (h : ∀ j < lineCount B, f (p + j) = if j = e.val then [w] else masslessLineFactor B E name j) :
    factorsWithLines (.idx 0) (.idx 1) (fun j => if j < p + lineCount B then f j else []) p B =
      (factorsAround B E name e).1 ++ w :: (factorsAround B E name e).2 := by
  let a := e.val + 1
  let L := B.take a
  let R := B.drop a
  let f₀ j := if j < p + lineCount B then f j else []
  have ha : a ≤ B.length := by have := e.isLt; unfold a lineCount at *; omega
  have hL : L.length = a := List.length_take_of_le ha
  have hB : L ++ R = B := List.take_append_drop a B
  have hLne : L ≠ [] := by intro h; simp [h, a] at hL
  have hLg : lineCount L = e.val := by simp [lineCount, hL, a]
  have hRe :
      factorsWithLines (.idx 0) (.idx 1) f₀ (p + L.length) R = (factorsAround B E name e).1 := by
    change _ = factorsWithLines (.idx 0) (.idx 1) (masslessLineFactor B E name) a R
    refine factorsWithLines_reindex (.idx 0) (.idx 1) f₀ _ _ _ _ fun j _ => ?_
    rw [hL, Nat.add_assoc]
    by_cases hj : a + j < lineCount B
    · have hm : a + j ≠ e.val := by unfold a; omega
      simp only [f₀, ite_eq_left (Nat.add_lt_add_left hj p), h _ hj, ite_eq_right hm]
    · have hj' : ¬ p + (a + j) < p + lineCount B := by omega
      simp only [f₀, ite_eq_right hj', masslessLineFactor, dite_eq_right hj]
  have hLe :
      factorsWithLines (.idx 0) (.idx 1) (fun j => if j < p + lineCount L then f₀ j else []) p L =
        (factorsAround B E name e).2 := by
    change _ = factorsWithLines (.idx 0) (.idx 1) (fun j => if j <
        e.val then masslessLineFactor B E name j else []) 0 L
    refine factorsWithLines_reindex (.idx 0) (.idx 1) _ _ _ _ _ fun j _ => ?_
    rw [Nat.zero_add, hLg]
    by_cases hj : j < e.val
    · have hj' : j < lineCount B := hj.trans e.isLt
      simp only [f₀, ite_eq_left hj, ite_eq_left (Nat.add_lt_add_left hj p),
        ite_eq_left (Nat.add_lt_add_left hj' p), h j hj', ite_eq_right (Nat.ne_of_lt hj)]
    · simp only [ite_eq_right hj, ite_eq_right (show ¬ p + j < p + e.val by omega)]
  change factorsWithLines (.idx 0) (.idx 1) f₀ p B = _
  calc
    _ = factorsWithLines (.idx 0) (.idx 1) f₀ p (L ++ R) :=
      congrArg (factorsWithLines (.idx 0) (.idx 1) f₀ p) hB.symm
    _ = _ := by
      rw [factorsWithLines_split (.idx 0) (.idx 1) f₀ p L R hLne, hRe, hLe, hLg]
      have hs : f₀ (p + e.val) = [w] := by
        simp [f₀, Nat.add_lt_add_left e.isLt p, h _ e.isLt]
      rw [hs, List.append_assoc, List.singleton_append]

/-! ### The weights and the trace of one term -/

/-- A line without a hard edge has an edge exactly if it has an edge that is not hard. -/
private theorem mem_matchedLines_sdiff_iff {α : Type*} [DecidableEq α]
    (V K : Finset (Sym2 α)) (a : α) (hk : a ∉ matchedLines K) :
    a ∈ matchedLines (V \ K) ↔ a ∈ matchedLines V := by
  constructor
  · exact fun h => matchedLines_mono Finset.sdiff_subset h
  · intro h
    obtain ⟨b, hb⟩ := mem_matchedLines.mp h
    exact mem_matchedLines.mpr ⟨b,
        Finset.mem_sdiff.mpr ⟨hb, fun hk' => hk (mem_matchedLines.mpr ⟨b, hk'⟩)⟩⟩

/-- **The weight of a matching** is the product of the weights in the block and outside. If the open
line has an edge outside, there is one more factor `c`. -/
theorem prod_weights_split {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (i : α ↪ β) (m : γ ↪ β) (a : γ)
    (U : Finset (Sym2 α)) (V K : Finset (Sym2 γ))
    (hV : IsMatching V) (hK : a ∉ matchedLines K)
    (hd : Disjoint (U.map i.sym2Map) (V.map m.sym2Map))
    (Ci Co : Sym2 β → ℝ) (Cu : Sym2 α → ℝ) (Cv Cv' : Sym2 γ → ℝ) (c : ℝ)
    (hu : ∀ u ∈ U, Ci (i.sym2Map u) = Cu u)
    (hk : ∀ u ∈ K, Ci (m.sym2Map u) = Cv u)
    (hv : ∀ u ∈ V \ K, Co (m.sym2Map u) = if a ∈ u then c * Cv' u else Cv' u)
    (hsub : K ⊆ V) :
    let H := U.map i.sym2Map ∪ K.map m.sym2Map
    let E := U.map i.sym2Map ∪ V.map m.sym2Map
    (∏ u ∈ H, Ci u) * (∏ u ∈ E \ H, Co u) =
      (∏ u ∈ U, Cu u) * ((∏ u ∈ K, Cv u) * (∏ u ∈ V \ K, Cv' u)) *
        (if a ∈ matchedLines V then c else 1) := by
  have hsub' : K.map m.sym2Map ⊆ V.map m.sym2Map := by
    intro u hu
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_map.mpr ⟨v, hsub hv', rfl⟩
  have hdiff : (U.map i.sym2Map ∪ V.map m.sym2Map) \ (U.map i.sym2Map ∪ K.map m.sym2Map) =
      (V \ K).map m.sym2Map := by
    rw [Finset.map_sdiff]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have hm : u ∈ U.map i.sym2Map → u ∉ V.map m.sym2Map :=
      fun ha hb => Finset.disjoint_left.mp hd ha hb
    tauto
  have hU : (∏ u ∈ U.map i.sym2Map, Ci u) = ∏ u ∈ U, Cu u := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl hu
  have hH : (∏ u ∈ K.map m.sym2Map, Ci u) = ∏ u ∈ K, Cv u := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl hk
  have hSoft :
      (∏ u ∈ (V \ K).map m.sym2Map, Co u) = (if a ∈ matchedLines V then c else 1) *
        ∏ u ∈ V \ K, Cv' u := by
    rw [Finset.prod_map]
    have hm : (if a ∈ matchedLines (V \ K) then c else 1) =
        (if a ∈ matchedLines V then c else 1) := by
      by_cases ha : a ∈ matchedLines V
      · simp only [ite_eq_left ha, ite_eq_left ((mem_matchedLines_sdiff_iff V K a hK).mpr ha)]
      · simp only [ite_eq_right ha, ite_eq_right (mt (mem_matchedLines_sdiff_iff V K a hK).mp ha)]
    rw [← hm]
    calc
      _ = ∏ u ∈ V \ K, if a ∈ u then c * Cv' u else Cv' u := Finset.prod_congr rfl hv
      _ = _ := prod_scale_at_line _ (hV.mono Finset.sdiff_subset) a c Cv'
  change (∏ u ∈ U.map i.sym2Map ∪ K.map m.sym2Map, Ci u) *
      (∏ u ∈ (U.map i.sym2Map ∪ V.map m.sym2Map) \ (U.map i.sym2Map ∪ K.map m.sym2Map), Co u) = _
  rw [Finset.prod_union (hd.mono_right hsub'), hdiff, hU, hH, hSoft]
  ring

/-- The trace with a closed piece around the open line, for both kinds of the factor `z` of this
line: open, or paired with a line outside. -/
private theorem traceIn_open_line (d : ℝ) (hd : d ≠ 0)
    (l r a b : List (Factor ℝ)) (c : ℝ) (z : Factor ℝ)
    (hn : ∀ x ∈ l ++ r, ∃ q, 2 ≤ q ∧ x = .site (.idx q)) (hp : PairedF (l ++ r))
    (hfull : PairedF (a ++ l ++ [z] ++ r ++ b)) :
    let k₀ := traceIn d (l ++ r) / 4
    let k₁ := traceIn d ([externalFactor] ++ l ++ .site (.idx 0) :: r) / (-(4 * d))
    let scalar := match z with | .prop _ => traceIn d (a ++ b) | .site _ => 0
    let slow := traceIn d (a ++ z :: b)
    let original :=
      match z with
      | .prop q => traceIn d (a ++ l ++ .prop (c * q) :: r ++ b)
      | .site q => c * traceIn d (a ++ l ++ .site q :: r ++ b)
    original = k₀ * scalar + (c * k₁) * (slow - scalar) := by
  obtain ⟨ha, hsep⟩ := pairedF_outside l r a [z] b hp hfull
  cases z with
  | prop q =>
    exact traceIn_closed_piece_prop d hd l r a b q c hn hp
      (fun i => by simpa only [List.append_assoc, List.singleton_append, countF_append,
        QED.DimReg.FormalTrace.countF_prop] using ha i)
      (fun i hi => by simpa only [List.append_assoc, List.singleton_append, countF_append,
        QED.DimReg.FormalTrace.countF_prop] using hsep i hi)
  | site q =>
    have ht := (traceIn_closed_piece d hd l r hn hp).1 a b q
      (by simpa only [List.append_assoc, List.singleton_append] using hsep)
      (by simpa only [List.append_assoc, List.singleton_append] using ha)
    simp only
    rw [ht]
    ring

/-- If all points are ends of photons, the letters of the external vertex and of the transfer do not
matter. -/
private theorem factorsWithLines_of_photons (pr ki : Letter ℝ) (f : ℕ → List (Factor ℝ)) (p : ℕ)
    (B : PhotonWord) (h : ∀ x ∈ B, ∃ i : Photon, x = .photon i) :
    factorsWithLines pr ki f p B = factorsWithLines (.idx 0) (.idx 1) f p B := by
  induction B generalizing p with
  | nil => rfl
  | cons x B ih =>
    obtain ⟨i, rfl⟩ := h x List.mem_cons_self
    rw [factorsWithLines_cons, factorsWithLines_cons,
        ih (p + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- The factor of a line with its mean multiplied by `c`; a matrix does not change. -/
def scaleMean (c : ℝ) : Factor ℝ → Factor ℝ
  | .prop q => .prop (c * q)
  | .site z => .site z

/-- **The block in the trace of a word.** The factors `f` belong to the word with the block, `g` to
the word with two unit points in its place, and `z` is the factor of the line between them. If this
line is open the trace is the sum of two terms; if it is paired only the term with the matrix is
there. -/
theorem traceIn_block (d : ℝ) (hd : d ≠ 0) (P B Q : PhotonWord)
    (E : Finset (Sym2 (Fin (lineCount B)))) (hE : IsMatching E)
    (name : Sym2 (Fin (lineCount B)) → ℕ) (hi : Set.InjOn name E) (hn : ∀ u ∈ E, 6 ≤ name u)
    (e : Fin (lineCount B)) (he : ∀ a, a ∉ matchedLines E ↔ a = e)
    (hBare : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hcount : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (f g : ℕ → List (Factor ℝ)) (c : ℝ) (z : Factor ℝ)
    (hp : ∀ j < P.length, f j = g j)
    (hq : ∀ j < Q.length, f (P.length + B.length + j) = g (P.length + 2 + j))
    (hr : f (P.length + lineCount B) = g (P.length + 1)) (hz : g P.length = [z])
    (hf : ∀ j < lineCount B,
      f (P.length + j) = if j = e.val then [scaleMean c z] else masslessLineFactor B E name j)
    (hfull : PairedF (F ++ factorsWithLines pr ki f 0 (P ++ B ++ Q))) :
    let l := (factorsAround B E name e).1
    let r := (factorsAround B E name e).2
    let a := F ++ factorsWithLines pr ki g (P.length + 2) Q ++ g (P.length + 1)
    let b := factorsWithLines pr ki g 0 P
    let k₀ := traceIn d (l ++ r) / 4
    let k₁ := traceIn d ([externalFactor] ++ l ++ .site (.idx 0) :: r) / (-(4 * d))
    let scalar := match z with | .prop _ => traceIn d (a ++ b) | .site _ => 0
    let markWeight := match z with | .prop _ => (1 : ℝ) | .site _ => c
    markWeight * traceIn d (F ++ factorsWithLines pr ki f 0 (P ++ B ++ Q)) =
      k₀ * scalar + (c * k₁) * (traceIn d (F ++ factorsWithLines pr ki g 0 (P ++₂ Q)) -
          scalar) := by
  let l := (factorsAround B E name e).1
  let r := (factorsAround B E name e).2
  let a := F ++ factorsWithLines pr ki g (P.length + 2) Q ++ g (P.length + 1)
  let b := factorsWithLines pr ki g 0 P
  have hB : B ≠ [] := by
    rintro rfl
    exact Fin.elim0 e
  obtain ⟨h₁, h₂⟩ := factorsWithLines_block pr ki f g F P B Q hB hp hq hr
  rw [factorsWithLines_of_photons pr ki _ _ _ hBare,
    factorsWithLines_eq_around B E name e P.length f (scaleMean c z) hf] at h₁
  have h₁' : F ++ factorsWithLines pr ki f 0 (P ++ B ++ Q) =
      a ++ l ++ scaleMean c z :: r ++ b := by
    simpa only [a, b, l, r, List.append_assoc, List.cons_append] using h₁
  have h₂' : F ++ factorsWithLines pr ki g 0 (P ++₂ Q) = a ++ z :: b := by
    rw [hz] at h₂
    simpa only [a, b, List.append_assoc, List.singleton_append] using h₂
  have hclose := pairedF_factorsAround B E hE name hi hn e
      ((partner_eq_self_iff hE e).mpr ((he e).mpr rfl))
    hBare hcount
  have hindex := exists_index_of_mem_factorsAround B E hE name hn e he hBare
  rw [h₁'] at hfull
  have hPaired : PairedF (a ++ l ++ [z] ++ r ++ b) := by
    intro q
    have ht := hfull q
    cases z <;> simpa only [scaleMean, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append, countF_append, QED.DimReg.FormalTrace.countF_prop,
      QED.DimReg.FormalTrace.countF_nil, Nat.zero_add] using ht
  have hterm := traceIn_open_line d hd l r a b c z hindex hclose hPaired
  change _ = _
  rw [h₁', h₂']
  cases z <;> simpa only [scaleMean, one_mul] using hterm

/-! ### The sum over the open line and the matchings in the block and outside -/

/-- The number of hard edges is the largest one exactly if this holds for the edges outside. -/
private theorem card_hard_edges_chart_iff {k m N : ℕ} (p : ℕ) (hp : p ≤ m) (hN : N = k + m)
    (n np nl : ℕ) (hk : k + 1 = 2 * n)
    (e : Fin k) (U : Finset (Sym2 (Fin k))) (V K : Finset (Sym2 (Option (Fin m))))
    (hx : IsChart e U V K) :
    let i := innerLine p hp hN
    let o := outerLine p hN
    let ranges : ∀ a, a ∈ Set.range i ↔ a ∉ Set.range o :=
      fun a => by rw [mem_range_innerLine p hp hN, mem_range_outerLine p hp hN]; omega
    let f := withOpenLine o (i e) ((ranges (i e)).mp ⟨e, rfl⟩)
    (U.map i.sym2Map ∪ K.map f.sym2Map).card + (n + np) = k + nl ↔ K.card + np = nl := by
  let i := innerLine p hp hN
  let o := outerLine p hN
  have ranges (a : Fin N) : a ∈ Set.range i ↔ a ∉ Set.range o := by
    rw [mem_range_innerLine p hp hN, mem_range_outerLine p hp hN]
    omega
  let f := withOpenLine o (i e) ((ranges (i e)).mp ⟨e, rfl⟩)
  have hSplit := (isSplitAt_map_iff i o ranges e U V K).mpr hx
  have hDis := disjoint_of_disjoint_matchedLines (IsSplitAt.disjoint_matchedLines hSplit)
  have hKs : K.map f.sym2Map ⊆ V.map f.sym2Map := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨u, hx.2.2.1 hu, rfl⟩
  have hCard : (U.map i.sym2Map ∪ K.map f.sym2Map).card = U.card + K.card := by
    rw [Finset.card_union_of_disjoint (hDis.mono_right hKs), Finset.card_map, Finset.card_map]
  have hU := hx.2.2.2.1
  have hUc := congrArg Finset.card hU
  rw [card_matchedLines hx.1, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ,
    Fintype.card_fin] at hUc
  change (U.map i.sym2Map ∪ K.map f.sym2Map).card + (n + np) = k + nl ↔ _
  rw [hCard]
  omega

/-- **The sum over the matchings of the word** as a sum over the open line, the matchings in the
block, and the matchings outside with their hard edges. -/
theorem sum_matchings_eq_sum_charts (S : Finset Photon) (v : PhotonWord) (hv : IsClosedCovered v)
    (bp : List PhotonWord) (B : PhotonWord) (bq : List PhotonWord)
    (hb : hardBlocks S v = bp ++ B :: bq) (hB : B.length ≠ 1) (hl : loosePoints S B = [])
    (t : Times) (ht : t ∈ orth Photon) (s : ℕ → ℝ) (hs : ∀ e, 0 ≤ s e)
    (f : Finset (Sym2 (Fin (lineCount v))) → Finset (Sym2 (Fin (lineCount v))) → ℝ)
    (hf : ∀ E H (a b : Fin (lineCount v)), s(a, b) ∈ H → innerPairing S v t (fun e => s e) a b = 0 →
      f E H = 0)
    (hN : lineCount v = lineCount B + lineCount (bp.flatten ++₁ bq.flatten)) :
    let w := bp.flatten ++₁ bq.flatten
    let p := bp.flatten.length
    let k := lineCount B
    let m := lineCount w
    let hp : p ≤ m := by simp [m, w, p, lineCount]
    let i := innerLine p hp hN
    let o := outerLine p hN
    let ranges : ∀ a, a ∈ Set.range i ↔ a ∉ Set.range o :=
      fun a => by rw [mem_range_innerLine p hp hN, mem_range_outerLine p hp hN]; omega
    let T := S \ photonsOf B
    (∑ E ∈ Finset.univ.filter IsMatching,
      ∑ H ∈ E.powerset.filter (fun H => H.card + hardPhotonCount S v = hardLineCount S v), f E H) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin k × Finset (Sym2 (Fin k)) ×
            Finset (Sym2 (Option (Fin m))) × Finset (Sym2 (Option (Fin m))) =>
            IsChart x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ x.2.2.2.card + hardPhotonCount T w =
                hardLineCount T w),
          let y := matchingOfChart i o ranges x
          f (y.2.1 ∪ y.2.2.1) (y.2.1 ∪ y.2.2.2) := by
  let w := bp.flatten ++₁ bq.flatten
  let p := bp.flatten.length
  let k := lineCount B
  let m := lineCount w
  let T := S \ photonsOf B
  have hp : p ≤ m := by simp [m, w, p, lineCount]
  let i := innerLine p hp hN
  let o := outerLine p hN
  have ranges (a : Fin (lineCount v)) : a ∈ Set.range i ↔ a ∉ Set.range o := by
    rw [mem_range_innerLine p hp hN, mem_range_outerLine p hp hN]
    omega
  let L := Finset.univ.filter (fun e : Fin (lineCount v) => p ≤ e.val ∧ e.val < p + k)
  have hL : L = Finset.univ.map i := by
    ext a
    have hmem : a ∈ Finset.univ.map i ↔ a ∈ Set.range i := by simp
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
    exact (mem_range_innerLine p hp hN a).symm
  obtain ⟨⟨hword, _, hw, _, hph, hlin, _⟩, _⟩ :=
    gaussian_of_block S v hv bp B bq hb hB .unit (Or.inr ⟨hl, rfl⟩) t ht s hs
  have hlen := length_block_eq hl (count_photon_block (hword ▸ hv) hw)
  have hvl : 0 < v.length := List.length_pos_iff.mpr hv.1
  have hv' := congrArg List.length hword
  simp only [List.length_append] at hv'
  have hgap : v.length - 1 = B.length - 1 + (p + 1 + bq.flatten.length - 1) := by
    simpa only [w, p, lineCount, List.length_append, List.length_cons, List.length_nil] using hN
  have hk : k + 1 = 2 * (photonsOf B).card := by unfold k lineCount; omega
  have hph' : hardPhotonCount S v = (photonsOf B).card + hardPhotonCount T w := by
    simpa only [(eq_of_loosePoints_nil hl).1] using hph
  have hd := sum_matchings_eq_sum_split S v hv bp B bq hb hB hl t ht s hs f hf
  change _ = _
  rw [hd]
  change (∑ x ∈ Finset.univ.filter (fun x : Fin (lineCount v) × Finset (Sym2 (Fin (lineCount v))) ×
      Finset (Sym2 (Fin (lineCount v))) × Finset (Sym2 (Fin (lineCount v))) =>
          IsSplitAt L x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      (x.2.1 ∪ x.2.2.2).card + hardPhotonCount S v = hardLineCount S v),
        f (x.2.1 ∪ x.2.2.1) (x.2.1 ∪ x.2.2.2)) = _
  rw [hL]
  have hstep := sum_isSplitAt_eq i o ranges
    (fun x => (x.2.1 ∪ x.2.2.2).card + hardPhotonCount S v = hardLineCount S v)
    (fun x => f (x.2.1 ∪ x.2.2.1) (x.2.1 ∪ x.2.2.2))
  refine Eq.trans ?_ (hstep.trans ?_)
  · refine Finset.sum_congr ?_ (by intro x _; rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · refine Finset.sum_congr ?_ (by intro x _; rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hph', hlin]
    refine and_congr_right fun hx => ?_
    exact card_hard_edges_chart_iff p hp hN (photonsOf B).card (hardPhotonCount T w)
        (hardLineCount T w) hk _ _ _ _ hx

/-- **The integrand of the coefficient `b`** by traces of the factors around the open line. -/
theorem scalarCoeff_eq_sum_traces (B : PhotonWord) (d : ℝ) (e : Fin (lineCount B)) (t : Times)
    (r : Fin (lineCount B) → ℝ) (hBare : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hcount : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) :
    let C := edgeWeight (fun a b : Fin (lineCount B) =>
      gramInv B t r (lineVector B a) (lineVector B b))
      (fun a b => gramInv_comm B t r (lineVector B a) (lineVector B b))
    scalarCoeff B d e t r = (-1) ^ lineCount B * (gram B t r).det ^ (-d / 2) *
      ∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a = e),
        let l := (factorsAround B E pairIndex e).1
        let r := (factorsAround B E pairIndex e).2
        (∏ u ∈ E, C u) * (traceIn d (l ++ r) / 4) := by
  rw [scalarCoeff_eq_sum_matchings]
  congr 1
  refine Finset.sum_congr rfl fun E hE => ?_
  obtain ⟨hv, ha⟩ := (Finset.mem_filter.mp hE).2
  have he := (partner_eq_self_iff hv e).mpr ((ha e).mpr rfl)
  have hl (u : Sym2 (Fin (lineCount B))) (_ : u ∈ E) : 6 ≤ pairIndex u := by
    unfold pairIndex
    omega
  rw [traceIn_massless B E hv pairIndex (pairIndex_injOn hv) hl e he d hBare hcount]

/-- **The integrand `vectorPart`** by traces of the factors around the open line, with one external
factor on each side. -/
theorem vectorPart_eq_sum_traces (B : PhotonWord) (d : ℝ) (e : Fin (lineCount B)) (t : Times)
    (r : Fin (lineCount B) → ℝ) (hBare : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hcount : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) :
    let C := edgeWeight (fun a b : Fin (lineCount B) =>
      gramInv B t r (lineVector B a) (lineVector B b))
      (fun a b => gramInv_comm B t r (lineVector B a) (lineVector B b))
    vectorPart B d e t r = (-1) ^ lineCount B * (gram B t r).det ^ (-d / 2) *
      ∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a = e),
        let l := (factorsAround B E pairIndex e).1
        let r := (factorsAround B E pairIndex e).2
        (∏ u ∈ E, C u) * (traceIn d ([externalFactor] ++ l ++ externalFactor :: r) /
          (-(4 * d))) := by
  rw [vectorPart_eq_sum_matchings]
  congr 1
  refine Finset.sum_congr rfl fun E hE => ?_
  obtain ⟨hv, ha⟩ := (Finset.mem_filter.mp hE).2
  have he := (partner_eq_self_iff hv e).mpr ((ha e).mpr rfl)
  have hl (u : Sym2 (Fin (lineCount B))) (_ : u ∈ E) : 6 ≤ pairIndex u := by
    unfold pairIndex
    omega
  rw [traceIn_external B E hv pairIndex (pairIndex_injOn hv) hl e he d hBare hcount]

/-- The coefficient of the slashed momentum as a sum over the open line. -/
theorem vectorCoeffSum_eq (B : PhotonWord) (d : ℝ) (t : Times) (r : ℕ → ℝ) :
    let h := fun e : Fin (lineCount B) => r e
    vectorCoeffSum d t B r = timeProduct t B *
      ∑ e : Fin (lineCount B), (1 - ∑ g : Fin (lineCount B),
          h g * gramInv B t h (lineVector B e) (lineVector B g)) *
        vectorPart B d e t h := by
  exact congrArg (fun x => timeProduct t B * x) (sum_vectorCoeff B d t _)

/-! ### The factors of the lines for a matching in the block and one outside -/

/-- The factor of a line for a matching, for any index set of the lines. -/
def matchedFactor {α : Type*} (E : Finset (Sym2 α)) (label : Sym2 α → ℕ)
    (m : α → ℝ) (a : α) : Factor ℝ :=
  if partner E a = a then .prop (m a) else .site (.idx (label s(a, partner E a)))

/-- The factor of a line under an embedding of the lines, with more edges that do not meet it. -/
private theorem matchedFactor_map {α β : Type*} [DecidableEq β] (i : α ↪ β)
    (E : Finset (Sym2 α)) (D : Finset (Sym2 β))
    (hE : IsMatching E) (hD : IsMatching (E.map i.sym2Map ∪ D))
    (label : Sym2 β → ℕ) (m : β → ℝ) (a : α) (ha : i a ∉ matchedLines D) :
    matchedFactor (E.map i.sym2Map ∪ D) label m (i a) =
      matchedFactor E (fun u => label (i.sym2Map u)) (fun a => m (i a)) a := by
  have hm := partner_union_left ((isMatching_map i E).mpr hE) hD (i a) ha
  rw [partner_map i E hE] at hm
  unfold matchedFactor
  rw [hm]
  by_cases h : partner E a = a
  · rw [ite_eq_left h, ite_eq_left (congrArg i h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (i.injective h'))]
    rfl

/-- The factor of a line with a partner does not depend on the means. -/
private theorem matchedFactor_of_partner {α : Type*} (E : Finset (Sym2 α)) (label : Sym2 α → ℕ)
    (m m' : α → ℝ) (a : α) (h : partner E a ≠ a) :
    matchedFactor E label m a = matchedFactor E label m' a := by
  simp only [matchedFactor, ite_eq_right h]

/-- A factor `c` in the mean of a line. -/
private theorem matchedFactor_scale {α : Type*} (E : Finset (Sym2 α)) (label : Sym2 α → ℕ)
    (m m' : α → ℝ) (c : ℝ) (a : α) (h : m a = c * m' a) :
    matchedFactor E label m a = scaleMean c (matchedFactor E label m' a) := by
  unfold matchedFactor
  split <;> simp [*, scaleMean]

/-- The matching in the block does not meet the lines outside, and the matching outside meets the
block only in the open line. -/
private theorem not_mem_matchedLines_of_isChart {α β γ : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] (i : α ↪ β) (o : γ ↪ β)
    (h : ∀ a, a ∈ Set.range i ↔ a ∉ Set.range o)
    (e : α) (U : Finset (Sym2 α)) (V K : Finset (Sym2 (Option γ)))
    (hx : IsChart e U V K) :
    let m := withOpenLine o (i e) ((h (i e)).mp ⟨e, rfl⟩)
    (∀ a, m a ∉ matchedLines (U.map i.sym2Map)) ∧
      (∀ a ≠ e, i a ∉ matchedLines (V.map m.sym2Map)) := by
  let m := withOpenLine o (i e) ((h (i e)).mp ⟨e, rfl⟩)
  have hU := hx.2.2.2.1
  constructor
  · intro a ha
    rw [matchedLines_map, hU] at ha
    obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp ha
    have hm : m a ∈ Set.range i := ⟨x, heq⟩
    have he : a = none := (withOpenLine_mem_range_iff i o h e a).mp hm
    subst a
    exact (Finset.mem_erase.mp hx).1 (i.injective heq)
  · intro a hne ha
    rw [matchedLines_map] at ha
    obtain ⟨x, _, heq⟩ := Finset.mem_map.mp ha
    have hm : m x ∈ Set.range i := ⟨a, heq.symm⟩
    obtain rfl := (withOpenLine_mem_range_iff i o h e x).mp hm
    exact hne ((i.injective heq).symm)

/-- The indices of the images of the edges are different and at least 6. -/
theorem pairIndex_map_injOn {α : Type*} {N : ℕ} (i : α ↪ Fin N) (U : Finset (Sym2 α))
    (E : Finset (Sym2 (Fin N))) (hE : IsMatching E) (hU : U.map i.sym2Map ⊆ E) :
    Set.InjOn (fun u => pairIndex (i.sym2Map u)) (U : Set (Sym2 α)) ∧
      ∀ u ∈ U, 6 ≤ pairIndex (i.sym2Map u) := by
  constructor
  · intro a ha b hb he
    exact i.sym2Map.injective (pairIndex_injOn hE
      (hU (Finset.mem_map.mpr ⟨a, ha, rfl⟩)) (hU (Finset.mem_map.mpr ⟨b, hb, rfl⟩)) he)
  · intro u _
    unfold pairIndex
    omega

/-- **The factors of the lines of the word** from those of the block with means zero and those
outside. The factor of the open line is that of `none` with its mean times `c`. -/
theorem matchedFactor_of_isChart {k n m : ℕ} (i : Fin k ↪ Fin n) (o : Fin m ↪ Fin n)
    (ranges : ∀ a, a ∈ Set.range i ↔ a ∉ Set.range o)
    (e : Fin k) (U : Finset (Sym2 (Fin k))) (V K : Finset (Sym2 (Option (Fin m))))
    (hx : IsChart e U V K) (M : Fin n → ℝ) (M' : Option (Fin m) → ℝ) (c : ℝ)
    (hm : ∀ f, M (o f) = M' (some f)) (hOpen : M (i e) = c * M' none) :
    let j := withOpenLine o (i e) ((ranges (i e)).mp ⟨e, rfl⟩)
    let E := U.map i.sym2Map ∪ V.map j.sym2Map
    let nU := fun u => pairIndex (i.sym2Map u)
    let nV := fun u => pairIndex (j.sym2Map u)
    (∀ a ≠ e, matchedFactor E pairIndex M (i a) = matchedFactor U nU (fun _ => 0) a) ∧
      (∀ f, matchedFactor E pairIndex M (o f) = matchedFactor V nV M' (some f)) ∧
      (matchedFactor E pairIndex M (i e) = scaleMean c (matchedFactor V nV M' none)) := by
  let j := withOpenLine o (i e) ((ranges (i e)).mp ⟨e, rfl⟩)
  let E := U.map i.sym2Map ∪ V.map j.sym2Map
  let nU := fun u => pairIndex (i.sym2Map u)
  let nV := fun u => pairIndex (j.sym2Map u)
  have hSplit := (isSplitAt_map_iff i o ranges e U V K).mpr hx
  have hE : IsMatching E := (IsSplitAt.isSaturatedOn hSplit).1
  have hU : IsMatching U := hx.1
  have hV : IsMatching V := hx.2.1
  obtain ⟨hUn, hVn⟩ := not_mem_matchedLines_of_isChart i o ranges e U V K hx
  have hVMap (a : Option (Fin m)) :
      matchedFactor E pairIndex M (j a) = matchedFactor V nV (fun a => M (j a)) a := by
    have hE' : IsMatching (V.map j.sym2Map ∪ U.map i.sym2Map) := by
      rw [Finset.union_comm]
      exact hE
    have h := matchedFactor_map j V (U.map i.sym2Map) hV hE' pairIndex M a (hUn a)
    rw [Finset.union_comm] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hnofix : partner U a ≠ a := by
      intro h
      have hmem : a ∈ matchedLines U := by
        rw [hx.2.2.2.1]
        exact Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      exact ((partner_eq_self_iff hU a).mp h) hmem
    exact (matchedFactor_map i U (V.map j.sym2Map) hU hE pairIndex M a (hVn a ha)).trans
      (matchedFactor_of_partner U nU _ _ a hnofix)
  · intro f
    change matchedFactor E pairIndex M (j (some f)) = _
    rw [hVMap]
    simp only [matchedFactor, show M (j (some f)) = M' (some f) from hm f, nV, j]
  · change matchedFactor E pairIndex M (j none) = _
    rw [hVMap]
    exact matchedFactor_scale V nV _ M' c none hOpen

/-! ### The word with two unit points -/

/-- The map of the edges that belongs to a bijection of the lines. -/
private def edgeEquiv {α β : Type*} (f : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map f
  invFun := Sym2.map f.symm
  left_inv u := by
    induction u using Sym2.ind with
    | _ a b => simp only [Sym2.map_mk, Equiv.symm_apply_apply]
  right_inv u := by
    induction u using Sym2.ind with
    | _ a b => simp only [Sym2.map_mk, Equiv.apply_symm_apply]

/-- A sum over subsets of the image of a set of edges. -/
theorem sum_powerset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (E : Finset (Sym2 α)) (ok : ℕ → Prop) (T : Finset (Sym2 β) → ℝ) :
    (∑ H ∈ (E.map f.sym2Map).powerset.filter (fun H => ok H.card), T H) =
      ∑ H ∈ E.powerset.filter (fun H => ok H.card), T (H.map f.sym2Map) := by
  symm
  refine Finset.sum_bij (fun H _ => H.map f.sym2Map) ?_ ?_ ?_ (by simp)
  · intro H hH
    obtain ⟨hs, hc⟩ := (Finset.mem_filter.mp hH)
    have hh : H ⊆ E := Finset.mem_powerset.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_map.mpr ⟨a, hh ha, rfl⟩
    · simpa only [Finset.card_map] using hc
  · intro U _ V _ h
    exact Finset.map_injective f.sym2Map h
  · intro H hH
    obtain ⟨hH', hc⟩ := Finset.mem_filter.mp hH
    have hs := Finset.mem_powerset.mp hH'
    have hr (u : Sym2 β) (hu : u ∈ H) (a : β) (ha : a ∈ u) : a ∈ Set.range f := by
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (hs hu)
      obtain ⟨b, _, hb⟩ := Sym2.mem_map.mp ha
      exact ⟨b, hb⟩
    obtain ⟨K, hK⟩ := exists_map_eq f H hr
    refine ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, hK⟩
    · intro z hz
      have hmem : f.sym2Map z ∈ H := hK ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩
      obtain ⟨u, hu, he⟩ := Finset.mem_map.mp (hs hmem)
      rwa [f.sym2Map.injective he] at hu
    · simpa only [← hK, Finset.card_map] using hc

/-- A sum over matchings with chosen edges after a renumbering of the lines. -/
private theorem sum_matchings_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α ≃ β) (ok : ℕ → Prop)
    (T : Finset (Sym2 β) → Finset (Sym2 β) → ℝ) :
    (∑ E ∈ Finset.univ.filter IsMatching, ∑ H ∈ E.powerset.filter (fun H => ok H.card), T E H) =
      ∑ E ∈ Finset.univ.filter IsMatching,
        ∑ H ∈ E.powerset.filter (fun H => ok H.card),
          T (E.map f.toEmbedding.sym2Map) (H.map f.toEmbedding.sym2Map) := by
  symm
  refine Finset.sum_bij (fun E _ => E.map f.toEmbedding.sym2Map) ?_ ?_ ?_ ?_
  · intro E hE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isMatching_map _ E).mpr (Finset.mem_filter.mp hE).2⟩
  · intro E _ E' _ h
    exact Finset.map_injective f.toEmbedding.sym2Map h
  · intro E hE
    let E' := (Equiv.finsetCongr (edgeEquiv f)).symm E
    have hEq : E'.map f.toEmbedding.sym2Map = E :=
      (Equiv.finsetCongr (edgeEquiv f)).apply_symm_apply E
    refine ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hEq⟩
    exact (isMatching_map _ _).mp (hEq.symm ▸ (Finset.mem_filter.mp hE).2)
  · intro E _
    exact (sum_powerset_map f.toEmbedding E ok (T (E.map f.toEmbedding.sym2Map))).symm

/-- If the terms with a chosen edge at the line `a` are zero, they can be left out. -/
private theorem sum_powerset_of_zero {α : Type*} [DecidableEq α]
    (a : α) (E : Finset (Sym2 α)) (ok : ℕ → Prop) (T : Finset (Sym2 α) → ℝ)
    (h : ∀ H, a ∈ matchedLines H → T H = 0) :
    (∑ H ∈ E.powerset.filter (fun H => ok H.card), T H) =
      ∑ H ∈ E.powerset.filter (fun H => ok H.card ∧ a ∉ matchedLines H), T H := by
  symm
  apply Finset.sum_subset
  · intro H hH
    obtain ⟨hm, hk, _⟩ := Finset.mem_filter.mp hH
    exact Finset.mem_filter.mpr ⟨hm, hk⟩
  · intro H hH hn
    obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hH
    apply h H
    by_contra ha
    exact hn (Finset.mem_filter.mpr ⟨hm, hk, ha⟩)

/-- The term of the limit of the integrand for the matching `V` with the hard edges `K`, without the
factor in front of the sum. -/
def limitEdgeTerm (S : Finset Photon) (w : PhotonWord) (d : ℝ) (t : Times)
    (r : Fin (lineCount w) → ℝ) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (V K : Finset (Sym2 (Fin (lineCount w)))) : ℝ :=
  (∏ u ∈ K, edgeWeight (fun a b : Fin (lineCount w) => innerPairing S w t r a b)
    (fun a b => leadingPairing_comm S w t r (hardPart S w a) (hardPart S w b)) u) *
  (∏ u ∈ V \ K, edgeWeight (fun a b : Fin (lineCount w) => outerPairing S w t r a b)
    (fun a b => leadingPairing_comm S w t r (slowLine S w t r a) (slowLine S w t r b)) u) *
  traceIn d (F ++ matchedWordFactors w V pairIndex (leadingMean S w t r) pr ki)

/-- **The limit of the integrand of the word with two unit points.** The new line has no hard edge.
-/
theorem limitIntegrand_doubled (S : Finset Photon) (bp bq : List PhotonWord)
    (h : hardBlocks S (bp.flatten ++₁ bq.flatten) = bp ++ [.unit] :: bq)
    (d : ℝ) (t : Times) (r : ℕ → ℝ) (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    let P := bp.flatten
    let Q := bq.flatten
    let w := P ++₁ Q
    let w₂ := P ++₂ Q
    let s := fun a : Fin (lineCount w₂) => insertZeroLine P.length r a
    let i := (doubledLineEquiv P Q).symm.toEmbedding
    limitIntegrand S w₂ d t F pr ki s =
      timeProduct t w₂ * (-1) ^ lineCount w₂ *
          ((leadingGram S w₂ t s).det ^ (-d / 2) * Real.exp (-leadingExponent S w₂ t s)) *
        ∑ V ∈ Finset.univ.filter IsMatching,
          ∑ K ∈ V.powerset.filter
            (fun K => K.card + hardPhotonCount S w = hardLineCount S w ∧ none ∉ matchedLines K),
              limitEdgeTerm S w₂ d t s F pr ki (V.map i.sym2Map) (K.map i.sym2Map) := by
  let P := bp.flatten
  let Q := bq.flatten
  let w := P ++₁ Q
  let w₂ := P ++₂ Q
  let s := fun a : Fin (lineCount w₂) => insertZeroLine P.length r a
  let i := (doubledLineEquiv P Q).symm.toEmbedding
  let T := limitEdgeTerm S w₂ d t s F pr ki
  have hd := hardCounts_doubled h
  change limitIntegrand S w₂ d t F pr ki s = _
  rw [limitIntegrand_eq_sum_matchings]
  change _ * (∑ V ∈ Finset.univ.filter IsMatching,
      ∑ K ∈ V.powerset.filter (fun K => K.card + hardPhotonCount S w₂ = hardLineCount S w₂),
      T V K) = _
  congr 1
  have hRe := sum_matchings_equiv (doubledLineEquiv P Q).symm
    (fun n => n + hardPhotonCount S w₂ = hardLineCount S w₂) T
  refine Eq.trans ?_ (hRe.trans ?_)
  · refine Finset.sum_congr ?_ fun V _ => ?_
    · ext V
      simp only [Finset.mem_filter]
    · refine Finset.sum_congr ?_ (by intro K _; rfl)
      ext K
      simp only [Finset.mem_filter]
  refine Finset.sum_congr rfl fun V _ => ?_
  have hdegs : hardPhotonCount S w₂ = hardPhotonCount S w ∧
      hardLineCount S w₂ = hardLineCount S w := hd.2
  rw [hdegs.1, hdegs.2]
  let TT (K : Finset (Sym2 (Option (Fin (lineCount w))))) := T (V.map i.sym2Map) (K.map i.sym2Map)
  have hZero (K : Finset (Sym2 (Option (Fin (lineCount w))))) (hK : none ∈ matchedLines K) : TT K =
      0 := by
    obtain ⟨b, hb⟩ := mem_matchedLines.mp hK
    have hm : s(i none, i b) ∈ K.map i.sym2Map := Finset.mem_map.mpr ⟨s(none, b), hb, rfl⟩
    have hn : innerPairing S w₂ t s (i none) (i b) = 0 := by
      change innerPairing S w₂ t s ((doubledLineEquiv P Q).symm none) (i b) = 0
      rw [doubledLineEquiv_symm_none]
      exact (innerPairing_newLine h t r (i b)).1
    have hz : edgeWeight (fun a b : Fin (lineCount w₂) => innerPairing S w₂ t s a b)
        (fun a b => leadingPairing_comm S w₂ t s (hardPart S w₂ a) (hardPart S w₂ b)) s(i none,
          i b) = 0 := by
      change innerPairing S w₂ t s (i none) (i b) / 2 = 0
      rw [hn, zero_div]
    unfold TT T limitEdgeTerm
    rw [Finset.prod_eq_zero hm hz, zero_mul, zero_mul]
  have hsum := sum_powerset_of_zero (none : Option (Fin (lineCount w))) V
    (fun n => n + hardPhotonCount S w = hardLineCount S w) TT hZero
  refine Eq.trans ?_ (hsum.trans ?_)
  · refine Finset.sum_congr ?_ (by intro K _; rfl)
    ext K
    simp only [Finset.mem_filter]
  · refine Finset.sum_congr ?_ (by intro K _; rfl)
    ext K
    simp only [Finset.mem_filter]
    rfl

/-- If the lines outside of the block have the same factors in both words, the pieces before and
after the block are the same. -/
theorem outer_factors_eq (P B Q : PhotonWord) (hB : B ≠ []) (f g : ℕ → List (Factor ℝ))
    (hf : ∀ j ≥ lineCount (P ++ B ++ Q), f j = []) (hg : ∀ j ≥ lineCount (P ++₂ Q), g j = [])
    (h : ∀ j < lineCount (P ++₁ Q), f (lineAfterInsert P.length (lineCount B) j) =
      g (lineAfterInsert P.length 1 j)) :
    (∀ j < P.length, f j = g j) ∧
    (∀ j < Q.length, f (P.length + B.length + j) = g (P.length + 2 + j)) ∧
      f (P.length + lineCount B) = g (P.length + 1) := by
  have hB' := List.length_pos_iff.mpr hB
  have hLen : lineCount (P ++₁ Q) = P.length + Q.length := by simp [lineCount]
  have hLen₂ := lineCount_doubled P Q
  have hLenV : lineCount (P ++ B ++ Q) = lineCount B + (P.length + Q.length) := by
    simp only [lineCount, List.length_append]
    omega
  constructor
  · intro j hj
    have hj' : j < lineCount (P ++₁ Q) := by rw [hLen]; omega
    simpa only [lineAfterInsert, ite_eq_left hj] using h j hj'
  constructor
  · intro j hj
    by_cases hQ : j + 1 < Q.length
    · have hj' : P.length + 1 + j < lineCount (P ++₁ Q) := by rw [hLen]; omega
      have hn : ¬ P.length + 1 + j < P.length := by omega
      have hi : P.length + 1 + j + lineCount B = P.length + B.length + j := by
        unfold lineCount; omega
      have hg' : P.length + 1 + j + 1 = P.length + 2 + j := by omega
      simpa only [lineAfterInsert, ite_eq_right hn, hi, hg'] using h (P.length + 1 + j) hj'
    · rw [hf _ (by rw [hLenV]; unfold lineCount; omega), hg _ (by rw [hLen₂, hLen]; omega)]
  · by_cases hQ : 0 < Q.length
    · have hp : P.length < lineCount (P ++₁ Q) := by rw [hLen]; omega
      simpa only [lineAfterInsert, lt_irrefl, ite_false] using h P.length hp
    · rw [hf _ (by rw [hLenV]; omega), hg _ (by rw [hLen₂, hLen]; omega)]

/-- The factor in front of the sum for the word with two unit points has the other sign, because
this word has one line more. -/
theorem prefactor_doubled (S : Finset Photon) (P Q : PhotonWord) (r : ℕ → ℝ) (t : Times) (d : ℝ) :
    let w := P ++₁ Q
    let w₂ := P ++₂ Q
    let r₂ := insertZeroLine P.length r
    timeProduct t w₂ * (-1 : ℝ) ^ lineCount w₂ *
      ((leadingGram S w₂ t (fun a => r₂ a)).det ^ (-d / 2) *
        Real.exp (-leadingExponent S w₂ t (fun a => r₂ a))) =
      -(timeProduct t w * (-1 : ℝ) ^ lineCount w *
        ((leadingGram S w t (fun a => r a)).det ^ (-d / 2) *
          Real.exp (-leadingExponent S w t (fun a => r a)))) := by
  have hp : photonsOf (P ++₂ Q) = photonsOf (P ++₁ Q) := by
    ext i
    simp [photonsOf]
  have ht : timeProduct t (P ++₂ Q) = timeProduct t (P ++₁ Q) := by unfold timeProduct; rw [hp]
  have hg := congrArg (fun n => (-1 : ℝ) ^ n) (lineCount_doubled P Q)
  have hQ := (pairings_doubled S P Q t r).1
  have hA := congrArg Matrix.det (leadingGram_doubled S P Q t r).1
  change _ = _
  rw [ht, hg, hQ, hA, pow_succ]
  ring

/-- The lines of the word with one unit point in the word with two unit points. -/
def oldLine (P Q : PhotonWord) :
    Fin (lineCount (P ++₁ Q)) ↪ Fin (lineCount (P ++₂ Q)) where
  toFun a := (doubledLineEquiv P Q).symm (some a)
  inj' _ _ h := Option.some.inj ((doubledLineEquiv P Q).symm.injective h)

/-- The factor of line `j` as a list; it is empty if there is no line `j`. -/
def factorsOfLine (w : PhotonWord) (E : Finset (Sym2 (Fin (lineCount w))))
    (name : Sym2 (Fin (lineCount w)) → ℕ) (m : ℕ → ℝ) (j : ℕ) : List (Factor ℝ) :=
  if h : j < lineCount w then [matchedLineFactor E name m ⟨j, h⟩] else []

/-- The list for a line of the word. -/
theorem factorsOfLine_val (w : PhotonWord) (E : Finset (Sym2 (Fin (lineCount w))))
    (name : Sym2 (Fin (lineCount w)) → ℕ) (m : ℕ → ℝ) (a : Fin (lineCount w)) :
    factorsOfLine w E name m a = [matchedLineFactor E name m a] := by
  unfold factorsOfLine
  rw [dite_eq_left a.isLt]

/-- If the new line is open and one leaves out its factor, the trace is that of the word with one
unit point. -/
theorem traceIn_skip_new_line (S : Finset Photon) (P Q : PhotonWord) (t : Times) (r : ℕ → ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (d : ℝ)
    (hF : HasClosedIndices F pr ki (P ++₁ Q))
    (E : Finset (Sym2 (Fin (lineCount (P ++₁ Q))))) (hE : IsMatching E) :
    let w := P ++₁ Q
    let w₂ := P ++₂ Q
    let i := oldLine P Q
    let m := leadingMean S w t (fun a => r a)
    let m₂ := leadingMean S w₂ t (fun a => insertZeroLine P.length r a)
    let g := factorsOfLine w₂ (E.map i.sym2Map) pairIndex m₂
    traceIn d (F ++ factorsWithLines pr ki (fun j => if j = P.length then [] else g j) 0 w₂) =
      traceIn d (F ++ matchedWordFactors w E pairIndex m pr ki) := by
  let w := P ++₁ Q
  let w₂ := P ++₂ Q
  let i := oldLine P Q
  let m := leadingMean S w t (fun a => r a)
  let m₂ := leadingMean S w₂ t (fun a => insertZeroLine P.length r a)
  let g := factorsOfLine w₂ (E.map i.sym2Map) pairIndex m₂
  let n := fun u => pairIndex (i.sym2Map u)
  let f := factorsOfLine w E n m
  obtain ⟨_, hMean, _⟩ := pairings_doubled S P Q t r
  have hRow (f : Fin (lineCount w)) : lineVector w₂ (i f) = lineVector w f := by
    unfold lineVector
    change (fun j => if j ∈ photonsOver w₂ ((doubledLineEquiv P Q).symm (some f)) then 1 else 0) = _
    rw [doubledLineEquiv_symm_some]
    have hc := photonsOver_insert_old P (.unit :: Q) .unit (by simp) f
    have hc' : photonsOver w₂ (lineAfterInsert P.length 1 f) = photonsOver w f := by
      simpa only [w, w₂, List.append_assoc, List.cons_append, List.nil_append] using hc
    rw [hc']
  have hM (a : Fin (lineCount w)) : m₂ (i a) = m a := hMean _ _ (hRow a)
  have hFactor (a : Fin (lineCount w)) :
      matchedLineFactor (E.map i.sym2Map) pairIndex m₂ (i a) = matchedLineFactor E n m a := by
    simp only [matchedLineFactor, partner_map i E hE, i.injective.eq_iff]
    by_cases ha : partner E a = a
    · simp only [ite_eq_left ha, hM]
    · simp only [ite_eq_right ha, n]
      rfl
  have hSkip (j : ℕ) (hj : j < (P ++ .unit :: Q).length) :
      (if lineAfterInsert P.length 1 j = P.length then [] else g (lineAfterInsert P.length 1 j)) =
        f j := by
    have hneq : lineAfterInsert P.length 1 j ≠ P.length := by
      unfold lineAfterInsert; split <;> omega
    rw [ite_eq_right hneq]
    by_cases hj' : j < lineCount w
    · let a : Fin (lineCount w) := ⟨j, hj'⟩
      have hi : (i a).val = lineAfterInsert P.length 1 j := doubledLineEquiv_symm_some P Q a
      rw [← hi]
      have hg' : g (i a) = [matchedLineFactor (E.map i.sym2Map) pairIndex m₂ (i a)] :=
        factorsOfLine_val w₂ _ _ _ (i a)
      have hf' : f j = [matchedLineFactor E n m a] := factorsOfLine_val w E n m a
      rw [hg', hf']
      exact congrArg (fun x => [x]) (hFactor a)
    · have hlen : lineCount w = P.length + Q.length := by simp [w, lineCount]
      have hp : P.length ≤ lineCount w := by rw [hlen]; omega
      have hj'' : ¬ lineAfterInsert P.length 1 j < lineCount w₂ := by
        rw [show lineCount w₂ = lineCount w + 1 from lineCount_doubled P Q, lineAfterInsert,
            ite_eq_right (show ¬ j < P.length by omega)]
        omega
      simp only [f, g, factorsOfLine, dite_eq_right hj', dite_eq_right hj'']
  have hCtx : factorsWithLines pr ki (fun j => if j = P.length then [] else g j) 0 w₂ =
      factorsWithLines pr ki f 0 w := by
    have hStep := factorsWithLines_insert_unit pr ki f (fun j => if j = P.length then [] else g j)
      P (.unit :: Q) hSkip (by simp)
    simpa only [w, w₂, List.append_assoc, List.cons_append, List.nil_append] using hStep
  have hv := (isMatching_map i E).mpr hE
  obtain ⟨hi, hn⟩ := pairIndex_map_injOn i E (E.map i.sym2Map) hv (by intro x hx; exact hx)
  have hRename := traceIn_change_indices w E hE n pairIndex hi (pairIndex_injOn hE) hn
    (fun _ _ => Nat.le_add_right _ _) d m F pr ki hF
  change traceIn d (F ++ factorsWithLines pr ki (fun j => if j = P.length then [] else g j) 0 w₂) =
      _
  rw [hCtx]
  exact hRename

end

end QED.FourLoop.GroupV.Word.Matching

end
