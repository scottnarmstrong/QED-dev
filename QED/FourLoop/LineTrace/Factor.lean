/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Reading

/-!
# The factors of a counterterm product from runs of the kernel

A factor is an electron line with the external vertex, or a line without it. In both cases the line
may have unit points.

* `lineValue`: the Pauli projection, or the trace of a line without external vertex;
* `factor_eq`: **the sum over a list of lines is the polynomial in a list of coefficients**.
-/

@[expose] public section

namespace QED.FourLoop.LineTrace

open QED.FourLoop.LineTrace.Kernel

/-- The terms of a line with or without external vertex. -/
def lineTerms (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) : List Term :=
  if .probe ∈ v then pauliTerms num m v else massTerms num m v

/-- The Pauli projection of a line, or the trace of a line without external vertex. -/
def lineValue {C : Type*} [CommRing C] (Δ : Data C) (num : List (ℕ × ℤ) → ℕ) (v : List Point) : C :=
  if .probe ∈ v then reading Δ num v
  else lineInv Δ num v * massSum Δ v

/-- The terms of a list of lines with weights. -/
def factorTerms (num : List (ℕ × ℤ) → ℕ) (places : List (ℤ × List Point)) : List Term :=
  places.flatMap fun x => lineTerms num x.1 x.2

/-- The test for two terms at a given place of the first word, read forwards or backwards. -/
def Term.likeAt (base : List ℕ) (n : ℕ) (r : Bool) (t t' : Term) : Bool :=
  eqP (prodP t.c) (prodP t'.c) && decide ((base ++ t.d).Perm t'.d) &&
    decide (t.q.length = t'.q.length) && decide (n < t.w.length) &&
    sameNames ((if r then t.w.reverse else t.w).rotate n) t'.w

/-- Two terms that pass the test at a given place and direction also pass the test `Term.like`. -/
theorem Term.like_of_likeAt {base : List ℕ} {n : ℕ} {r : Bool} {t t' : Term}
    (h : t.likeAt base n r t' = true) : t.like base t' = true := by
  simp only [Term.likeAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [Term.like, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
  cases r
  · exact .inl (List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨n, List.mem_range.2 h4, rfl⟩, h5⟩)
  · exact .inr (List.any_eq_true.2
      ⟨_, List.mem_map.2 ⟨n, List.mem_range.2 (by rwa [List.length_reverse]), rfl⟩, h5⟩)

/-- The test for two lists of terms with hints: for each term its partner among the terms that are
left, the place where one begins to read, and the direction. -/
def matchBy (base : List ℕ) : List (ℕ × ℕ × Bool) → List Term → List Term → Bool
  | [], [], l => l.isEmpty
  | h :: hs, t :: ws, l => match l[h.1]? with
    | some t' => t.likeAt base h.2.1 h.2.2 t' && matchBy base hs ws (l.eraseIdx h.1)
    | none => false
  | _, _, _ => false

/-- **Two lists of terms that pass the test have the same sum.** -/
theorem matchBy_sum {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) {base : List ℕ}
    {hints : List (ℕ × ℕ × Bool)} {ws l : List Term}
    (hw : ∀ t ∈ ws, LineTrace.closed t.q t.w = true)
    (h : matchBy base hints ws l = true) :
    (l.map (Term.trace Δ)).sum = (base.map Δ.inv).prod * (ws.map (Term.trace Δ)).sum := by
  induction ws generalizing l hints with
  | nil =>
    cases hints with
    | nil =>
      rw [matchBy, List.isEmpty_iff] at h
      rw [h, List.map_nil, List.sum_nil, mul_zero]
    | cons => cases h
  | cons t ws ih =>
    cases hints with
    | nil => cases h
    | cons x hints =>
      rw [matchBy] at h
      split at h
      · rename_i t' hl
        obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.1 hl
        rw [Bool.and_eq_true] at h
        rw [← ((List.getElem_cons_eraseIdx_perm hx).map (Term.trace Δ)).sum_eq, List.map_cons,
          List.sum_cons, Term.like_trace hs (hw t List.mem_cons_self) (Term.like_of_likeAt h.1),
          ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) h.2, List.map_cons, List.sum_cons,
          mul_add]
      · cases h

/-- The conditions for a list of lines and the words of a program. -/
structure FactorReads (num : List (ℕ × ℤ) → ℕ) (base : List ℕ) (hints : List (ℕ × ℕ × Bool))
    (places : List (ℤ × List Point)) (ws : List Term) : Prop where
  kick : ∀ x ∈ places, .kick ∉ x.2
  closed : allClosed (factorTerms num places) = true
  same : matchBy base hints ws (factorTerms num places) = true

/-- The sum of the traces of the terms of a line is `m` times the value of the line. -/
theorem lineTerms_sum {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
    (num : List (ℕ × ℤ) → ℕ) (m : ℤ) {v : List Point} (hv : .kick ∉ v)
    (hc : allClosed (lineTerms num m v) = true) :
    ((lineTerms num m v).map (Term.trace Δ)).sum = m * lineValue Δ num v := by
  rw [lineTerms] at hc ⊢
  rw [lineValue]
  split_ifs at hc ⊢
  · exact pauliTerms_sum hs h1 num m hv hc
  · exact massTerms_sum num m v

/-- If the words of a program pass the test with hints against a list of lines, then the weighted
sum of the values of the lines is the sum of the traces of the words times the common inverse
lines. -/
theorem factors_sum {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
    {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {places : List (ℤ × List Point)} {ws : List Term}
    (hw : ∀ t ∈ ws, LineTrace.closed t.q t.w = true) {hints : List (ℕ × ℕ × Bool)}
    (h : FactorReads num base hints places ws) :
    (places.map fun x => (x.1 : C) * lineValue Δ num x.2).sum =
      (base.map Δ.inv).prod * (ws.map (Term.trace Δ)).sum := by
  rw [← matchBy_sum hs hw h.same]
  have hk := h.kick
  have hc := h.closed
  clear h
  induction places with
  | nil => rfl
  | cons x l ih =>
    rw [factorTerms, List.flatMap_cons, allClosed, List.all_append, Bool.and_eq_true] at hc
    rw [factorTerms, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih (fun y hy => hk y (List.mem_cons_of_mem _ hy)) hc.2,
      lineTerms_sum hs h1 num x.1 (hk x List.mem_cons_self) hc.1, factorTerms]

/-- **The value of a factor as a polynomial.** -/
theorem factor_eq {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {places : List (ℤ × List Point)}
    {L : Lay} {Z μ : ℕ} {G : Gram} (h5 : ∀ i j, 5 ≤ i ∨ 5 ≤ j → G i j = [])
    (h1 : G 0 0 = [(0, 1)]) {l : List Ins} {ws : List Term} {S : List (List (ℕ × ℤ))}
    {T : Target} {basis : ℕ → V} {q : Prog} {e : ℕ} (hw : words l = some ws)
    {hints : List (ℕ × ℕ × Bool)}
    (hr : FactorReads num base hints places ws) (hs : Side L Z G ws S μ T)
    (hb : ∀ i < 5, basis i = .mk (compOf [(i, 1)]) ((L.tab Z G).dots [(i, 1)]))
    (hq : (L.tab Z G).compile l [⟨[], L.k0⟩] = some q) (hrun : L.run basis q e T = true)
    {R : Type*} [CommRing R] (δ : R) (u : ℕ → Rˣ) :
    (places.map fun x => (x.1 : R) * lineValue (dataAt δ u G) num x.2).sum =
      (base.map (dataAt δ u G).inv).prod * (4 * L.valueAt T δ u) := by
  have hG : G.Symm := ⟨hs.comm, h5⟩
  rw [factors_sum (Δ := dataAt δ u G) ⟨(hG.data u).comm, (hG.data u).zero⟩
    (by simp [dataAt, linOf, h1]) (closed_of_words hw)
    hr,
    trace_eq_at h5 hw hs hb hq hrun δ u]

end QED.FourLoop.LineTrace

end
