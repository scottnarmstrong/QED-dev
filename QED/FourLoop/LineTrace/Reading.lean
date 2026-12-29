/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.AnyDim
public import QED.FourLoop.LineTrace.Frames
public import QED.FourLoop.LineTrace.Text

/-!
# The Pauli projection of electron lines from a run of the kernel

* `readings_sum`: if the words of a program pass the test `matchAll`, their traces are the Pauli
  projections of the electron lines in a list, with weights;
* `reading_eq`: **the sum of these projections is the polynomial in a list of coefficients**, for
  every dimension and all values of the labels that are units.
-/

@[expose] public section

namespace QED.FourLoop.LineTrace

open QED.FourLoop.LineTrace.Kernel

/-- The terms of a list of lines with weights. -/
def allTerms (num : List (ℕ × ℤ) → ℕ) (places : List (ℤ × List Point)) : List Term :=
  places.flatMap fun x => pauliTerms num x.1 x.2

/-- The conditions for a list of lines and the words of a program. -/
structure Reads (num : List (ℕ × ℤ) → ℕ) (base : List ℕ) (places : List (ℤ × List Point))
    (ws : List Term) : Prop where
  kick : ∀ x ∈ places, .kick ∉ x.2
  closed : allClosed (allTerms num places) = true
  same : matchAll base ws (allTerms num places) = true

/-- If the words of a program pass the test against a list of lines, then the weighted sum of the
Pauli projections of the lines is the sum of the traces of the words times the common inverse
lines. -/
theorem readings_sum {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
    {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {places : List (ℤ × List Point)} {ws : List Term}
    (hw : ∀ t ∈ ws, LineTrace.closed t.q t.w = true) (h : Reads num base places ws) :
    (places.map fun x => (x.1 : C) * reading Δ num x.2).sum =
      (base.map Δ.inv).prod * (ws.map (Term.trace Δ)).sum := by
  rw [← matchAll_sum hs hw h.same]
  have hk := h.kick
  have hc := h.closed
  clear h
  induction places with
  | nil => rfl
  | cons x l ih =>
    rw [allTerms, List.flatMap_cons, allClosed, List.all_append, Bool.and_eq_true] at hc
    rw [allTerms, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih (fun y hy => hk y (List.mem_cons_of_mem _ hy)) hc.2,
      pauliTerms_sum hs h1 num x.1 (hk x List.mem_cons_self) hc.1, allTerms]

/-- **The Pauli projections of electron lines as a polynomial.** -/
theorem reading_eq {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {places : List (ℤ × List Point)}
    {L : Lay} {Z μ : ℕ} {G : Gram} (h5 : ∀ i j, 5 ≤ i ∨ 5 ≤ j → G i j = [])
    (h1 : G 0 0 = [(0, 1)]) {l : List Ins} {ws : List Term} {S : List (List (ℕ × ℤ))}
    {T : Target} {basis : ℕ → V} {q : Prog} {e : ℕ} (hw : words l = some ws)
    (hr : Reads num base places ws) (hs : Side L Z G ws S μ T)
    (hb : ∀ i < 5, basis i = .mk (compOf [(i, 1)]) ((L.tab Z G).dots [(i, 1)]))
    (hq : (L.tab Z G).compile l [⟨[], L.k0⟩] = some q) (hrun : L.run basis q e T = true)
    {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * reading (dataAt δ u G) num x.2).sum =
      (base.map (dataAt δ u G).inv).prod * (4 * L.valueAt T δ u) := by
  have hG : G.Symm := ⟨hs.comm, h5⟩
  rw [readings_sum (Δ := dataAt δ u G) ⟨(hG.data u).comm, (hG.data u).zero⟩
    (by simp [dataAt, linOf, h1]) (closed_of_words hw)
    hr,
    trace_eq_at h5 hw hs hb hq hrun δ u]

end QED.FourLoop.LineTrace

end
