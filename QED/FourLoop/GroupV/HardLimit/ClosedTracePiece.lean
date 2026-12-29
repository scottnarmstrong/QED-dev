/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions

/-!
# A closed piece of a trace is a number

`wordTrace_closed_piece`: if the indices of two pieces `l₁` and `l₂` of a trace are paired among
themselves, and at most one other letter `z` stands between them, then the trace is a number times
the trace without the two pieces. The number does not depend on `z` and on the rest of the trace.

The proof is an induction on the length of the pieces. A template (`Letter Unit`) marks the place of
the letter `z` by a vector; `fill z` puts the letter there.
-/

@[expose] public section

open QED QED.DimReg
open QED.DimReg.FormalTrace
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

local notation "indexCount" => QED.DimReg.FormalTrace.count

/-! ### Templates

A template uses unit vectors to mark the places of the same arbitrary letter. -/

/-- The letter `z` at the marked places of a template. -/
private def fill (z : Letter ℝ) : Letter Unit → Letter ℝ
  | .vec _ => z
  | .idx q => .idx q

/-- The copies of `z` that a template contains. -/
private def openLetters (z : Letter ℝ) (w : List (Letter Unit)) : List (Letter ℝ) :=
  List.replicate (vecs w).length z

/-- An index gives no copy. -/
@[local simp] private theorem openLetters_idx (z : Letter ℝ) (q : ℕ)
    (w : List (Letter Unit)) : openLetters z (.idx q :: w) = openLetters z w := rfl

/-- A marked place gives one copy. -/
@[local simp] private theorem openLetters_vec (z : Letter ℝ) (u : Unit)
    (w : List (Letter Unit)) : openLetters z (.vec u :: w) = z :: openLetters z w := rfl

/-- The copies in two pieces. -/
@[local simp] private theorem openLetters_append (z : Letter ℝ) (w v : List (Letter Unit)) :
    openLetters z (w ++ v) = openLetters z w ++ openLetters z v := by
  simp only [openLetters, vecs, List.filterMap_append, List.length_append, List.replicate_add]

/-- The copies do not depend on the order. -/
private theorem openLetters_perm (z : Letter ℝ) {w v : List (Letter Unit)} (h : w.Perm v) :
    openLetters z w = openLetters z v := by
  unfold openLetters vecs
  rw [(h.filterMap _).length_eq]

/-- Filling a template adds the indices of the inserted letters. -/
private theorem count_fill (r : ℕ) (z : Letter ℝ) (w : List (Letter Unit)) :
    indexCount r (w.map (fill z)) = indexCount r w + indexCount r (openLetters z w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | vec u =>
      cases z <;> simp only [List.map_cons, fill, openLetters_vec, count_vec, count_idx, ih]
      omega
    | idx q => simp only [List.map_cons, fill, openLetters_idx, count_idx, ih]; omega

/-- The indices of a filled template between two other pieces. -/
private theorem count_filled_context (r : ℕ) (z : Letter ℝ) (w : List (Letter Unit))
    (a c : List (Letter ℝ)) :
    indexCount r (a ++ w.map (fill z) ++ c) = indexCount r w +
        indexCount r (a ++ openLetters z w ++ c) := by
  simp only [count_append, count_fill]
  omega

/-- The paired template and its disjoint paired context give a paired word. -/
private theorem paired_filled_context {z : Letter ℝ} {w : List (Letter Unit)}
    {a c : List (Letter ℝ)} (hw : Paired w)
    (hdis : ∀ r, indexCount r w ≠ 0 → indexCount r (a ++ openLetters z w ++ c) = 0)
    (hp : Paired (a ++ openLetters z w ++ c)) : Paired (a ++ w.map (fill z) ++ c) := by
  intro r
  rw [count_filled_context]
  by_cases hr : indexCount r w = 0
  · simpa only [hr, zero_add] using hp r
  · simpa only [hdis r hr, add_zero] using hw r

/-- The scalar works for every filling and every disjoint paired context. -/
private def Contracts (d : ℝ) (w : List (Letter Unit)) : Prop :=
  ∃ κ : ℝ, ∀ (a c : List (Letter ℝ)) (z : Letter ℝ),
    (∀ r, indexCount r w ≠ 0 → indexCount r (a ++ openLetters z w ++ c) = 0) →
    Paired (a ++ openLetters z w ++ c) →
    letterTrace d traceForm (a ++ w.map (fill z) ++ c) =
      κ * letterTrace d traceForm (a ++ openLetters z w ++ c)

/-- The scalar product is symmetric. -/
private theorem traceForm_comm (x y : ℝ) :
    traceForm x y = traceForm y x := by simp only [traceForm, mul_comm]

/-- A new pair keeps a word paired. -/
private theorem paired_add_pair {q : ℕ} {w : List (Letter ℝ)}
    (hw : Paired w) (hq : indexCount q w = 0) : Paired (.idx q :: .idx q :: w) := by
  intro r
  by_cases hr : q = r
  · subst r
    right
    simp [hq]
  · simpa only [count_idx, ite_eq_right hr, add_zero] using hw r

/-- Swapping the first copy of `q` past `z` gives a shorter term with `z` moved to the second copy.
-/
private theorem trace_swap_pair (d : ℝ) (q : ℕ) (a m c : List (Letter ℝ)) (z : Letter ℝ)
    (hp : Paired (a ++ z :: (m ++ c))) (hq : indexCount q (a ++ z :: (m ++ c)) = 0) :
    letterTrace d traceForm (a ++ .idx q :: z :: (m ++ .idx q :: c)) +
      letterTrace d traceForm (a ++ z :: .idx q :: (m ++ .idx q :: c)) =
      -2 * letterTrace d traceForm (a ++ (m ++ z :: c)) := by
  have hle := count_le_cons q z (m ++ c)
  have ha : indexCount q (a ++ m) = 0 := by simp only [count_append] at hq hle ⊢; omega
  have hc : indexCount q c = 0 := by simp only [count_append] at hq hle; omega
  have hput : (a ++ (m ++ .idx q :: c)).map (Letter.put q z) = a ++ (m ++ z :: c) := by
    simpa only [List.append_assoc] using put_split ha hc z
  have hpair := paired_add_pair hp hq
  cases z with
  | vec v =>
    have hv : Paired (.idx q :: (a ++ (m ++ .idx q :: c))) := by
      intro r
      have hr := hpair r
      simp only [count_append, count_vec, count_idx] at hr ⊢
      omega
    have h := letterTrace_swap_idx d traceForm_comm a (m ++ .idx q :: c) v q hv
    rw [hput] at h
    rw [add_comm]
    exact h
  | idx r =>
    have hqr : q ≠ r := by
      intro e
      subst r
      simp [count_append] at hq
    have hi : Paired (.idx q :: .idx r :: (a ++ (m ++ .idx q :: c))) := by
      intro s
      have hs := hpair s
      simp only [count_append, count_idx] at hs ⊢
      omega
    rw [letterTrace_swap_idx_idx d traceForm_comm a (m ++ .idx q :: c) hqr hi, hput]

/-- The indices of a template with one more pair. -/
private theorem count_pair (r q : ℕ) (p m s : List (Letter Unit)) :
    indexCount r (p ++ .idx q :: (m ++ .idx q :: s)) =
      indexCount r (p ++ m ++ s) + (if q = r then 2 else 0) := by
  simp only [count_append, count_idx]
  split_ifs <;> omega

/-- A pair of indices gives no copy. -/
private theorem openLetters_pair (z : Letter ℝ) (q : ℕ) (p m s : List (Letter Unit)) :
    openLetters z (p ++ .idx q :: (m ++ .idx q :: s)) = openLetters z (p ++ m ++ s) := by
  simp only [openLetters_append, openLetters_idx, List.append_assoc]

/-- An index that is not in the larger template is not in the smaller one, and is not the new pair.
-/
private theorem pair_disjoint {p m s : List (Letter Unit)} {q : ℕ} {b : List (Letter ℝ)}
    (h : ∀ r, indexCount r (p ++ .idx q :: (m ++ .idx q :: s)) ≠ 0 → indexCount r b = 0) :
    (∀ r, indexCount r (p ++ m ++ s) ≠ 0 → indexCount r b = 0) ∧ indexCount q b = 0 := by
  simp only [count_pair] at h
  exact ⟨fun r hr => h r (by omega), h q (by simp)⟩

/-- Removing adjacent copies multiplies the coefficient by `-d`. -/
private theorem contracts_adjacent (d : ℝ) (q : ℕ) (p s : List (Letter Unit))
    (hp : Paired (p ++ s)) (hq : indexCount q (p ++ s) = 0) (h : Contracts d (p ++ s)) :
    Contracts d (p ++ .idx q :: .idx q :: s) := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨-d * κ, ?_⟩
  intro a c z hdis hbase
  have hopen : openLetters z (p ++ .idx q :: .idx q :: s) = openLetters z (p ++ s) := by
    simpa only [List.append_nil, List.nil_append] using openLetters_pair z q p [] s
  rw [hopen] at hdis hbase ⊢
  have hdisPair := pair_disjoint (p := p) (m := []) (s := s) (q := q) hdis
  simp only [List.append_nil] at hdisPair
  obtain ⟨hdis', hqOutside⟩ := hdisPair
  have hp' := paired_filled_context hp hdis' hbase
  have hq' : indexCount q (a ++ (p ++ s).map (fill z) ++ c) = 0 := by
    rw [count_filled_context, hq, hqOutside, zero_add]
  have step := letterTrace_idx_idx d traceForm_comm (a ++ p.map (fill z)) (s.map (fill z) ++ c) q
    (by simpa only [List.map_append, List.append_assoc] using hp')
    (by simpa only [List.map_append, List.append_assoc] using hq')
  have scaledWord := hκ a c z hdis' hbase
  simp only [List.map_append, List.map_cons, fill, List.append_assoc,
      List.cons_append] at step scaledWord ⊢
  rw [step, scaledWord, mul_assoc]

/-- One swap expresses the coefficient through the moved pair and the shorter template. -/
private theorem contracts_pair_step (d : ℝ) (q : ℕ) (p m s : List (Letter Unit)) (x : Letter Unit)
    (hp : Paired (p ++ (x :: m) ++ s)) (hq : indexCount q (p ++ (x :: m) ++ s) = 0)
    (hmoved : Contracts d ((p ++ [x]) ++ .idx q :: (m ++ .idx q :: s)))
    (hshorter : Contracts d (p ++ m ++ x :: s)) :
    Contracts d (p ++ .idx q :: ((x :: m) ++ .idx q :: s)) := by
  obtain ⟨κMoved, hκMoved⟩ := hmoved
  obtain ⟨κShorter, hκShorter⟩ := hshorter
  refine ⟨-2 * κShorter - κMoved, ?_⟩
  intro a c z hdis hbase
  rw [openLetters_pair] at hdis hbase ⊢
  obtain ⟨hdis', hqOutside⟩ := pair_disjoint hdis
  have hsplit : (p ++ [x]) ++ m ++ s = p ++ (x :: m) ++ s := by
    simp [List.append_assoc]
  have hperm : (p ++ (x :: m) ++ s).Perm (p ++ m ++ x :: s) := by
    simpa only [List.append_assoc, List.cons_append] using
      (List.perm_middle (a := x) (l₁ := m) (l₂ := s)).symm.append_left p
  have moved := hκMoved a c z
  simp only [openLetters_pair, count_pair, hsplit] at moved
  have movedEq := moved (by simpa only [count_pair] using hdis) hbase
  have shorter := hκShorter a c z
  rw [← openLetters_perm z hperm] at shorter
  have shorterEq := shorter (fun r hr => hdis' r (by rwa [count_perm hperm r])) hbase
  have hp' := paired_filled_context hp hdis' hbase
  have hq' : indexCount q (a ++ (p ++ (x :: m) ++ s).map (fill z) ++ c) = 0 := by
    rw [count_filled_context, hq, hqOutside, zero_add]
  have swap := trace_swap_pair d q (a ++ p.map (fill z)) (m.map (fill z)) (s.map (fill z) ++ c)
    (fill z x)
    (by simpa only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] using hp')
    (by simpa only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] using hq')
  simp only [List.map_append, List.map_cons, fill, List.append_assoc,
    List.cons_append, List.nil_append] at movedEq shorterEq ⊢
  simp only [List.append_assoc, fill] at swap
  rw [movedEq, shorterEq] at swap
  linear_combination swap

/-- Move the first copy to the second by induction on the intervening letters. -/
private theorem contracts_pair (d : ℝ) (q : ℕ) (m : List (Letter Unit)) :
    ∀ (p s : List (Letter Unit)), Paired (p ++ m ++ s) → indexCount q (p ++ m ++ s) = 0 →
      (∀ w : List (Letter Unit), w.length = p.length + m.length + s.length →
        Paired w → Contracts d w) → Contracts d (p ++ .idx q :: (m ++ .idx q :: s)) := by
  induction m with
  | nil =>
    intro p s hp hq hsmall
    simp only [List.append_nil] at hp hq
    exact contracts_adjacent d q p s hp hq (hsmall (p ++ s) (by simp) hp)
  | cons x m ih =>
    intro p s hp hq hsmall
    have hsplit : (p ++ [x]) ++ m ++ s = p ++ (x :: m) ++ s := by
      simp [List.append_assoc]
    have moved := ih (p ++ [x]) s (hsplit.symm ▸ hp) (hsplit.symm ▸ hq) fun w hwlen hw =>
      hsmall w (by simp only [List.length_append, List.length_cons, List.length_nil] at hwlen ⊢;
                   omega) hw
    have hperm : (p ++ (x :: m) ++ s).Perm (p ++ m ++ x :: s) := by
      simpa only [List.append_assoc, List.cons_append] using
        (List.perm_middle (a := x) (l₁ := m) (l₂ := s)).symm.append_left p
    have shorter := hsmall (p ++ m ++ x :: s)
      (by simp only [List.length_append, List.length_cons]; omega) (hp.perm hperm)
    exact contracts_pair_step d q p m s x hp hq moved shorter

/-- Every paired template contracts by induction on its length. -/
private theorem contracts_template (d : ℝ) (w : List (Letter Unit)) (hw : Paired w) :
    Contracts d w := by
  suffices h : ∀ (n : ℕ) (v : List (Letter Unit)), v.length = n → Paired v → Contracts d v
    from h w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv hp
    cases v with
    | nil => exact ⟨1, fun a c z _ _ => by simp [openLetters, vecs]⟩
    | cons x v =>
      cases x with
      | vec u =>
        obtain ⟨κ, hκ⟩ := ih v.length (by simp at hv; omega) v rfl (paired_vec.mp hp)
        refine ⟨κ, ?_⟩
        intro a c z hdis hbase
        have h := hκ (a ++ [z]) c z
        simp only [openLetters_vec, count_vec, List.map_cons, fill, List.append_assoc,
          List.cons_append] at h hdis hbase ⊢
        exact h hdis hbase
      | idx q =>
        obtain ⟨m, s, rfl, _, _⟩ := exists_split hp.count_one
        obtain ⟨hq, hms⟩ := (hp.perm (.cons _ List.perm_middle)).of_pair
        exact contracts_pair d q m [] s hms hq fun t htlen ht =>
          ih t.length (by simp at hv htlen; omega) t rfl ht

/-- The indices of a list of factors without lines. -/
private theorem count_sites (r : ℕ) (w : List (Letter ℝ)) :
    countF r (w.map Factor.site) = indexCount r w := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp only [List.map_cons, countF_vec, countF_idx,
      count_vec, count_idx, ih]

/-- Expanding a list of sites simply prepends its letters. -/
private theorem ev_sites (f : List (Letter ℝ) → ℝ) (w : List (Letter ℝ)) (c : List (Factor ℝ)) :
    ev f 1 (w.map Factor.site ++ c) = ev (fun m => f (w ++ m)) 1 c := by
  induction w generalizing f with
  | nil => rfl
  | cons x w ih => simp only [List.map_cons, List.cons_append, ev_site, ih]

/-- Expanding the outside factors preserves their index counts and the scalar coefficient. -/
private theorem contracts_factors {d : ℝ} {w : List (Letter Unit)} (h : Contracts d w) :
    ∃ κ : ℝ, ∀ (a c : List (Factor ℝ)) (z : Letter ℝ),
      (∀ r, indexCount r w ≠ 0 → countF r (a ++ (openLetters z w).map Factor.site ++ c) = 0) →
      PairedF (a ++ (openLetters z w).map Factor.site ++ c) →
      wordTrace d traceForm 1 (a ++ ((w.map (fill z)).map Factor.site) ++ c) =
        κ * wordTrace d traceForm 1 (a ++ (openLetters z w).map Factor.site ++ c) := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨κ, ?_⟩
  intro a c z hdis hp
  simp only [wordTrace_eq_ev, List.append_assoc]
  rw [ev_append _ _ a, ev_append _ _ a]
  simp only [ev_sites]
  rw [← ev_mul]
  refine ev_congr fun l hl => ?_
  rw [← ev_mul]
  refine ev_congr fun m hm => ?_
  have counts (r : ℕ) : indexCount r (l ++ openLetters z w ++ m) =
      countF r (a ++ (openLetters z w).map Factor.site ++ c) := by
    simp only [count_append, countF_append, count_sites, hl, hm]
  simpa only [List.append_assoc] using hκ l m z
    (fun r hr => (counts r).trans (hdis r hr)) (fun r => by rw [counts]; exact hp r)

/-- A list of index sites gives a template with no marked positions. -/
private theorem exists_index_template (w : List (Factor ℝ))
    (h : ∀ x ∈ w, ∃ q, x = .site (.idx q)) :
    ∃ t : List (Letter Unit), (∀ z, openLetters z t = []) ∧
      (∀ z, (t.map (fill z)).map Factor.site = w) ∧ (∀ r, indexCount r t = countF r w) := by
  induction w with
  | nil => exact ⟨[], fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons x w ih =>
    obtain ⟨q, rfl⟩ := h x (by simp)
    obtain ⟨t, hopen, hfill, hcount⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨.idx q :: t, ?_, ?_, ?_⟩
    · intro z
      exact hopen z
    · intro z
      simp only [List.map_cons, fill, hfill]
    · intro r
      simp only [count_idx, countF_idx, hcount]

/-- **A closed piece of a trace is a number.** The letters of `l₁` and `l₂` are paired among
themselves; between them stands one other letter, or nothing. -/
theorem wordTrace_closed_piece (d : ℝ) (l₁ l₂ : List (Factor ℝ))
    (hsites : ∀ x ∈ l₁ ++ l₂, ∃ q, x = .site (.idx q)) (hp : PairedF (l₁ ++ l₂)) :
    (∃ κ : ℝ, ∀ (a c : List (Factor ℝ)) (z : Letter ℝ),
      (∀ q, countF q (l₁ ++ l₂) ≠ 0 → countF q (a ++ .site z :: c) = 0) →
      PairedF (a ++ .site z :: c) →
      wordTrace d traceForm 1 (a ++ l₁ ++ .site z :: l₂ ++ c) =
          κ * wordTrace d traceForm 1 (a ++ .site z :: c)) ∧
    ∃ κ : ℝ, ∀ a c : List (Factor ℝ), (∀ q, countF q (l₁ ++ l₂) ≠ 0 → countF q (a ++ c) = 0) →
      PairedF (a ++ c) →
      wordTrace d traceForm 1 (a ++ l₁ ++ l₂ ++ c) = κ * wordTrace d traceForm 1 (a ++ c) := by
  obtain ⟨p, hpOpen, hpFill, hpCount⟩ := exists_index_template l₁ fun x hx =>
    hsites x (List.mem_append_left _ hx)
  obtain ⟨s, hsOpen, hsFill, hsCount⟩ := exists_index_template l₂ fun x hx =>
    hsites x (List.mem_append_right _ hx)
  have hps : Paired (p ++ s) := fun r => by
    simpa only [count_append, hpCount, hsCount, ← countF_append] using hp r
  have hmarked : Paired (p ++ .vec () :: s) := fun r => by
    simpa only [count_append, count_vec] using hps r
  constructor
  · obtain ⟨κ, hκ⟩ := contracts_factors (contracts_template d _ hmarked)
    simp only [openLetters_append, openLetters_vec, hpOpen, hsOpen, List.nil_append,
      List.map_append, List.map_cons, List.map_nil, fill, hpFill, hsFill, List.cons_append,
      List.append_assoc, count_append, count_vec, hpCount, hsCount, ← countF_append] at hκ
    refine ⟨κ, fun a c z hdis hpair => ?_⟩
    simpa only [List.append_assoc, List.cons_append] using hκ a c z hdis hpair
  · obtain ⟨κ, hκ⟩ := contracts_factors (contracts_template d _ hps)
    simp only [openLetters_append, hpOpen, hsOpen, List.nil_append, List.map_append, List.map_nil,
      hpFill, hsFill, List.append_assoc, count_append, hpCount, hsCount, ← countF_append] at hκ
    refine ⟨κ, fun a c hdis hpair => ?_⟩
    simpa only [List.append_assoc] using hκ a c (.vec 0) hdis hpair

end

end QED.FourLoop.GroupV.Word

end
