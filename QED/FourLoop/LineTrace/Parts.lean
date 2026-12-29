/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Factor

/-!
# Parts of the Pauli projection of a line

The run of a long word needs too much memory for one file. The projection is a sum over the places
of the transfer, so each file can take some of the places.

* `partValue`: the part at transfer zero, if wanted, and the first order for some places;
* `partTerms_sum`: the sum of the traces of the terms of a part;
* `reading_parts`: **the projection is the sum of its parts**;
* `partValue_eq`: **the value of a part as a polynomial**.
-/

@[expose] public section

namespace QED.FourLoop.LineTrace

open QED.FourLoop.LineTrace.Kernel

/-- The transfer behind the point `g`, with the sign of its side. -/
def kickValue {C : Type*} [CommRing C] (Δ : Data C) (num : List (ℕ × ℤ) → ℕ) (v : List Point)
    (g : ℕ) : C :=
  (if .probe ∈ v.take (g + 1) then 1 else -1) * lineInv Δ num (v.insertIdx (g + 1) .kick) *
    kickSum Δ (v.insertIdx (g + 1) .kick)

/-- A part of the projection: transfer zero if `r`, and the first order for the places `gs`. -/
def partValue {C : Type*} [CommRing C] (Δ : Data C) (num : List (ℕ × ℤ) → ℕ) (v : List Point)
    (r : Bool) (gs : List ℕ) : C :=
  (if r then 2 * lineInv Δ num v * restSum Δ v else 0) + (gs.map (kickValue Δ num v)).sum

/-- **The projection is the sum of its parts.** -/
theorem reading_parts {C : Type*} [CommRing C] (Δ : Data C) (num : List (ℕ × ℤ) → ℕ)
    (v : List Point) {ps : List (Bool × List ℕ)}
    (h1 : (ps.map fun p => if p.1 then 1 else 0).sum = 1)
    (h2 : (ps.flatMap Prod.snd).Perm (List.range (v.length - 1))) :
    (ps.map fun p => partValue Δ num v p.1 p.2).sum = reading Δ num v := by
  have h3 : reading Δ num v = 2 * lineInv Δ num v * restSum Δ v +
      ((List.range (v.length - 1)).map (kickValue Δ num v)).sum := rfl
  have key (ps : List (Bool × List ℕ)) : (ps.map fun p => partValue Δ num v p.1 p.2).sum =
      ((ps.map fun p => if p.1 then 1 else 0).sum : ℕ) * (2 * lineInv Δ num v * restSum Δ v) +
        ((ps.flatMap Prod.snd).map (kickValue Δ num v)).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.map_append, List.sum_append, partValue]
      split_ifs <;> push_cast <;> ring
  rw [key, h1, h3, (h2.map _).sum_eq, Nat.cast_one, one_mul]

/-- The terms of a part. -/
def partTerms (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) (r : Bool) (gs : List ℕ) :
    List Term :=
  (if r then restTerms num m v else []) ++ gs.flatMap fun g =>
    kickTerms num (if .probe ∈ v.take (g + 1) then m else -m) (v.insertIdx (g + 1) .kick)

/-- The sum of the traces of the terms of a part is `m` times the value of the part. -/
theorem partTerms_sum {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
    (num : List (ℕ × ℤ) → ℕ) (m : ℤ) {v : List Point} (hv : .kick ∉ v) {r : Bool} {gs : List ℕ}
    (hc : allClosed (partTerms num m v r gs) = true) :
    ((partTerms num m v r gs).map (Term.trace Δ)).sum = m * partValue Δ num v r gs := by
  rw [allClosed, partTerms, List.all_append, Bool.and_eq_true] at hc
  rw [partTerms, List.map_append, List.sum_append, partValue, mul_add]
  congr 1
  · cases r
    · simp
    · exact restTerms_sum hs h1 num m hv hc.1
  · replace hc := hc.2
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.flatMap_cons, List.all_append, Bool.and_eq_true] at hc
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih hc.2,
        kickTerms_sum hs h1 num _ hc.1, List.map_cons, List.sum_cons, mul_add, kickValue]
      split_ifs <;> push_cast <;> ring

/-- The conditions for a part of a line and the words of a program. -/
structure PartReads (num : List (ℕ × ℤ) → ℕ) (base : List ℕ) (hints : List (ℕ × ℕ × Bool)) (m : ℤ)
    (v : List Point) (r : Bool) (gs : List ℕ) (ws : List Term) : Prop where
  kick : .kick ∉ v
  closed : allClosed (partTerms num m v r gs) = true
  same : matchBy base hints ws (partTerms num m v r gs) = true

instance (num : List (ℕ × ℤ) → ℕ) (base : List ℕ) (hints : List (ℕ × ℕ × Bool)) (m : ℤ)
    (v : List Point) (r : Bool) (gs : List ℕ) (ws : List Term) :
    Decidable (PartReads num base hints m v r gs ws) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.kick, h.closed, h.same⟩⟩

/-- **The value of a part as a polynomial.** -/
theorem partValue_eq {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {m : ℤ} {v : List Point} {r : Bool}
    {gs : List ℕ} {L : Lay} {Z μ : ℕ} {G : Gram} (h5 : ∀ i j, 5 ≤ i ∨ 5 ≤ j → G i j = [])
    (h1 : G 0 0 = [(0, 1)]) {l : List Ins} {ws : List Term} {S : List (List (ℕ × ℤ))}
    {T : Target} {basis : ℕ → V} {q : Prog} {e : ℕ} (hw : words l = some ws)
    {hints : List (ℕ × ℕ × Bool)}
    (hr : PartReads num base hints m v r gs ws) (hs : Side L Z G ws S μ T)
    (hb : ∀ i < 5, basis i = .mk (compOf [(i, 1)]) ((L.tab Z G).dots [(i, 1)]))
    (hq : (L.tab Z G).compile l [⟨[], L.k0⟩] = some q) (hrun : L.run basis q e T = true)
    {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (m : R) * partValue (dataAt δ u G) num v r gs =
      (base.map (dataAt δ u G).inv).prod * (4 * L.valueAt T δ u) := by
  have hG : G.Symm := ⟨hs.comm, h5⟩
  have hd : (dataAt δ u G).Symm := ⟨(hG.data u).comm, (hG.data u).zero⟩
  rw [← partTerms_sum hd (by simp [dataAt, linOf, h1]) num m hr.kick hr.closed,
    matchBy_sum hd (closed_of_words hw) hr.same, trace_eq_at h5 hw hs hb hq hrun δ u]

end QED.FourLoop.LineTrace

end
