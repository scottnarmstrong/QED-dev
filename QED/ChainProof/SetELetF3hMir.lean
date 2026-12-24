/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterSplit
public import QED.ThreeLoopE.SetEThmRF3hDat
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The mirror symmetry of the data of f3h

The graph f3h is symmetric under the exchange of the photons `1`, `2` together with the electron
lines `4`, `5` (the electron parameters `1`, `2`). `mirOK X X' ex` is the kernel check that the term
`X'` of the data is the mirror image of the term `X`; `ex` is the exponent of `X'` in the order of
that of `X`. `letterEq_mir` moves `LetterEq` from `X` to `X'`.
-/

public section

open QED.ThreeLoopE

namespace QED.ChainProof.SetECrossMaj.F3h

@[expose] section Check

/-- The mirror image of a monomial in the six parameters. -/
def mirM : List ℕ → List ℕ
  | [a, b, c, d, e, f] => [a, c, b, d, f, e]
  | m => m

/-- The mirror image of an atom of the data. -/
def mirA (a : ℕ) : ℕ := [2, 3, 0, 1, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13, 14].getD a a

/-- The atoms of a monomial of the data in the mirror image, in increasing order. -/
def mirN (m : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let l := m.map fun q => (mirA q.1, q.2)
  l.filter (fun q => Nat.blt q.1 2) ++ l.filter fun q => !Nat.blt q.1 2

/-- `q` is the mirror image of `p`. -/
def mirP (p q : ThmR.Poly) : Bool :=
  p.all (fun m => m.1.length == 6) && q.isPerm (p.map fun m => (mirM m.1, m.2))

/-- The term `X'` is the mirror image of the term `X`. -/
def mirOK (D : ThmR.Data) (X X' : ThmR.Term) (ex : List (ℕ × ℕ)) : Bool :=
  mirP (D.p X.u) (D.p X'.u) && (X'.ex.isPerm ex && (X.ex.length == ex.length &&
    ((X.ex.zip ex).all (fun e => mirP (D.p e.1.1) (D.p e.2.1) && mirP (D.p e.1.2) (D.p e.2.2)) &&
      (X'.num.isPerm (X.num.map fun m => (m.1, mirN m.2)) &&
        ((List.range 15).all fun a => mirP (D.at a).1 (D.at (mirA a)).1 &&
          mirP (D.p (D.at a).2) (D.p (D.at (mirA a)).2)) &&
        X.num.all fun m => m.2.all fun q => Nat.blt q.1 15))))

end Check

/-- The mirror image of the parameters. -/
@[expose] def mirX (x : ℕ → ℂ) (i : ℕ) : ℂ := x ([0, 2, 1, 3, 5, 4].getD i i)

variable {D : ThmR.Data} {X X' : ThmR.Term} {ex : List (ℕ × ℕ)}

theorem evM_mirM (x : ℕ → ℂ) {m : List ℕ} (h : m.length = 6) :
    ThmR.evM (mirM m) x = ThmR.evM m (mirX x) := by
  match m, h with
  | [a, b, c, d, e, f], _ =>
    simp only [mirM, ThmR.evM, mirX, List.getD_cons_zero, List.getD_cons_succ]
    ring

theorem ev_mir (x : ℕ → ℂ) {p q : ThmR.Poly} (h : mirP p q = true) :
    ThmR.ev q x = ThmR.ev p (mirX x) := by
  simp only [mirP, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rw [ThmR.ev, ((List.isPerm_iff.1 h.2).map _).sum_eq, List.map_map, ThmR.ev]
  exact congrArg _ (List.map_congr_left fun m hm => by
    rw [Function.comp_apply, evM_mirM x (h.1 m hm)])

theorem evA_mir (x : ℕ → ℂ) (h : ∀ a < 15, mirP (D.at a).1 (D.at (mirA a)).1 = true ∧
      mirP (D.p (D.at a).2) (D.p (D.at (mirA a)).2) = true) {m : List (ℕ × ℕ)}
    (hm : ∀ q ∈ m, q.1 < 15) : D.evA (mirN m) x = D.evA m (mirX x) := by
  rw [ThmR.Data.evA, mirN, ((List.filter_append_perm _ _).map _).prod_eq, List.map_map,
    ThmR.Data.evA]
  refine congrArg _ (List.map_congr_left fun q hq => ?_)
  obtain ⟨h1, h2⟩ := h q.1 (hm q hq)
  simp only [Function.comp_apply, ev_mir x h1, ev_mir x h2]

theorem tval_mir (h : mirOK D X X' ex = true) (d : ℂ) (x : ℕ → ℂ) :
    D.tval X' d x = D.tval X d (mirX x) := by
  simp only [mirOK, Bool.and_eq_true] at h
  obtain ⟨hU, hp, hl, he, ⟨hn, ha⟩, hb⟩ := h
  have ha : ∀ a < 15, mirP (D.at a).1 (D.at (mirA a)).1 = true ∧
      mirP (D.p (D.at a).2) (D.p (D.at (mirA a)).2) = true := fun a h15 => by
    simpa using List.all_eq_true.1 ha a (List.mem_range.2 h15)
  have hb : ∀ m ∈ X.num, ∀ q ∈ m.2, q.1 < 15 := fun m hm q hq =>
    Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hb m hm) q hq)
  have e1 : (X'.num.map fun m => ThmR.evC m.1 d * D.evA m.2 x).sum =
      (X.num.map fun m => ThmR.evC m.1 d * D.evA m.2 (mirX x)).sum := by
    rw [((List.isPerm_iff.1 hn).map _).sum_eq, List.map_map]
    exact congrArg _ (List.map_congr_left fun m hm => by
      rw [Function.comp_apply, evA_mir x ha (hb m hm)])
  have e2 : ∀ l l' : List (ℕ × ℕ), l.length = l'.length → (l.zip l').all (fun e =>
      mirP (D.p e.1.1) (D.p e.2.1) && mirP (D.p e.1.2) (D.p e.2.2)) = true →
      (l'.map fun e => ThmR.ev (D.p e.1) x / ThmR.ev (D.p e.2) x) =
        l.map fun e => ThmR.ev (D.p e.1) (mirX x) / ThmR.ev (D.p e.2) (mirX x) := by
    intro l
    induction l with
    | nil => intro l' h _; rw [List.length_eq_zero_iff.1 h.symm]; rfl
    | cons e l ih =>
      intro l' h1 h2
      cases l' with
      | nil => simp at h1
      | cons e' l' =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h2
        rw [List.map_cons, List.map_cons, ih l' (by simpa using h1) h2.2, ev_mir x h2.1.1,
          ev_mir x h2.1.2]
  rw [ThmR.Data.tval, ThmR.Data.tval, e1, ev_mir x hU, ((List.isPerm_iff.1 hp).map _).sum_eq,
    e2 _ _ (beq_iff_eq.1 hl) he]

/-- The exchange of `1` and `2`. -/
@[expose] def sw : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem ext_mir (a y : Fin 3 → ℝ) : ThmR.ext (Fin.append (a ∘ sw) (y ∘ sw)) =
    mirX (ThmR.ext (Fin.append a y)) := by
  funext i
  by_cases h : i < 6
  · interval_cases i <;> rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have e : [0, 2, 1, 3, 5, 4].getD (6 + k) (6 + k) = 6 + k :=
      by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp), Option.getD_none]
    rw [mirX, e, ThmR.ext, ThmR.ext, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- **The mirror image of a letter of f3h.** -/
theorem letterEq_mir {w : ℂ → ℂ} {j k : ℕ} {L : List LVal} (ex : List (ℕ × ℕ))
    (h : mirOK SetEF3h.R.data (SetEF3h.R.data.terms.getD j ⟨0, [], []⟩)
      (SetEF3h.R.data.terms.getD k ⟨0, [], []⟩) ex = true)
    (hL : LetterEq (q := 3) (dataLetter w SetEF3h.R.data j) L) :
    LetterEq (q := 3) (dataLetter w SetEF3h.R.data k) L := by
  refine hL.rename sw sw fun d a y => ?_
  rw [dataLetter, dataLetter, ThmR.Data.letter, ThmR.Data.letter, ext_mir, tval_mir h]
  refine congrArg _ (congrArg (· * _) ?_)
  have hn : SetEF3h.R.data.nu = [1, 1, 1, 4, 2, 2] := by decide +kernel
  rw [hn, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.prod_univ_three, Function.comp_apply]
  change (a 0 : ℂ) ^ 0 * (a 1 : ℂ) ^ 0 * (a 2 : ℂ) ^ 0 *
    ((y 0 : ℂ) ^ 3 * (y 1 : ℂ) ^ 1 * (y 2 : ℂ) ^ 1) =
      (a 0 : ℂ) ^ 0 * (a 2 : ℂ) ^ 0 * (a 1 : ℂ) ^ 0 *
        ((y 0 : ℂ) ^ 3 * (y 2 : ℂ) ^ 1 * (y 1 : ℂ) ^ 1)
  ring

end QED.ChainProof.SetECrossMaj.F3h
