/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelLayouts

/-! # The change from scalar products to labels: the run

* `use_spec`, `uses_spec`: the uses of a step;
* `claims_run`: **if the run on claims accepts a program, the claims of its registers have the same
  total value at the end as at the start**. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace (Data Gram linOf dataAt)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Mv LP)
open PackedTest.Lab
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high
variable {K : Type*} [CommRing K] {δ : K} {two : Kˣ} {u : ℕ → Kˣ} {P : Par}

/-- The conditions on the numbers: `two` is 2, and the scalar products are symmetric with the square
1 of the external momentum. -/
structure Nums (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par) : Prop where
  two : (two : K) = 2
  symm : (dataAt δ u P.G).Symm
  one : (dataAt δ u P.G).gram 0 0 = 1

/-- **Every use is right.** -/
theorem use_spec (hn : Nums δ two u P) {new c c' : Cl} {j : ℕ} {a : Use} {ts : List MT}
    (h : use P new j a c = some (ts, c')) :
    (∀ t ∈ ts, t.j = j) ∧ Right δ two u P new c c' ts := by
  unfold use at h
  split at h
  · split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨fun t ht => by rw [List.mem_singleton.mp ht], hc ▸ all_spec _⟩
  · split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, h1, h2, h3, h4⟩ := hc
    refine ⟨fun t ht => ?_, mul_spec h1 h3 h4⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht; rfl
  · split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, h2, h3⟩ := hc
    exact ⟨fun t ht => by rw [List.mem_singleton.mp ht], cop_spec h3⟩
  · split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, h2, h3, h4⟩ := hc
    refine ⟨fun t ht => ?_, con_spec h2 h3 h4⟩
    obtain ⟨k, _, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht; rfl
  · split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, h2⟩ := hc
    refine ⟨fun t ht => ?_, zer_spec hn.symm hn.one h2⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht; rfl
  · split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain rfl := hc
    refine ⟨fun t ht => ?_, wei_spec hn.two⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht; rfl
  · split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, h2, h3⟩ := hc
    exact ⟨fun t ht => by rw [List.mem_singleton.mp ht], fin_one h2 h3⟩
  · split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, h2, h3, h4⟩ := hc
    refine ⟨fun t ht => ?_, fin_vec h2 h3 h4 hn.two⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht; rfl
  · cases h

/-! ### Registers with claims -/

/-- The value of the state `S` with the claim `c`. -/
noncomputable def vl (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par) (c : Cl) (S : St) : K :=
  Lf (QED.FourLoop.LineTrace.dataAt δ u P.G |> ev) (val δ two u P c) S
/-- Each register has keys as its claim says. -/
def Claims : List Cl → List St → Prop
  | [], [] => True
  | c :: R, S :: L => Keyed (ok c) S ∧ Claims R L
  | _, _ => False
/-- The sum of the values of the claims. -/
noncomputable def total (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par) : List Cl → List St → K
  | c :: R, S :: L => vl δ two u P c S + total δ two u P R L
  | _, _ => 0

/-- One register gets another claim, which leaves the part `x`. -/
theorem claims_set {R : List Cl} {L : List St} (h : Claims R L) {j : ℕ} {c c' : Cl} (hj : R[j]? =
    some c) {x : K}
    (h1 : Keyed (ok c) (L.getD j 0) → Keyed (ok c') (L.getD j 0) ∧
      vl δ two u P c (L.getD j 0) = vl δ two u P c' (L.getD j 0) + x) :
    Keyed (ok c) (L.getD j 0) ∧ Claims (R.set j c') L ∧ total δ two u P R L =
        total δ two u P (R.set j c') L + x := by
  induction R generalizing L j with
  | nil => cases hj
  | cons a R ih =>
    cases L with
    | nil => exact h.elim
    | cons S L =>
      cases j with
      | zero =>
        obtain rfl := Option.some.inj hj
        obtain ⟨h2, h3⟩ := h1 h.1
        refine ⟨h.1, ⟨h2, h.2⟩, ?_⟩
        rw [List.set_cons_zero, total, total, show vl δ two u P a S = _ from h3]
        change vl δ two u P c' S + x + _ = _
        ring
      | succ j =>
        obtain ⟨h2, h3, h4⟩ := ih h.2 hj h1
        refine ⟨h2, ⟨h.1, h3⟩, ?_⟩
        rw [List.set_cons_succ, total, total, h4]; ring

/-- **The uses of a step.** -/
theorem uses_spec (hn : Nums δ two u P) {new : Cl} {us : List (Use × ℕ)} {R R' : List Cl}
    {ts : List MT}
    (h : uses P new us R = some (ts, R')) {L : List St} (hL : Claims R L) :
    Claims R' L ∧ Keyed (ok new) (tsum L ts) ∧ total δ two u P R L = total δ two u P R' L +
        vl δ two u P new (tsum L ts) := by
  induction us generalizing R ts with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hL, Submodule.zero_mem _, by rw [tsum, List.map_nil, List.sum_nil, vl, map_zero,
        add_zero]⟩
  | cons a us ih =>
    obtain ⟨a, j⟩ := a
    rw [uses] at h
    split at h
    · cases h
    · rename_i c hj
      split at h
      · cases h
      · rename_i ts1 c' hu
        split at h
        · cases h
        · rename_i ts2 R2 hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨h1, h2⟩ := use_spec hn hu
          have h3 : (ts1.map fun t => C t.c • mT t (L.getD j 0)).sum = tsum L ts1 := by
            rw [tsum]; exact congrArg _ (List.map_congr_left fun t ht => by rw [h1 t ht])
          have h4 (hk : Keyed (ok c) (L.getD j 0)) := group (ev (dataAt δ u P.G)) (fun k hk =>
              (h2 k hk).2) hk
          rw [h3] at h4
          obtain ⟨h5, h6, h7⟩ := claims_set (δ := δ) (two := two) (u := u) (P := P) hL hj (c' := c')
            (x := vl δ two u P new (tsum L ts1)) fun hk =>
              ⟨keyed_iff.mpr fun k hk' => (h2 k (hk.at k hk')).1, (h4 hk).2⟩
          obtain ⟨h8, h9, h10⟩ := ih hs h6
          rw [tsum_append]
          exact ⟨h8, Submodule.add_mem _ (h4 h5).1 h9, by rw [h7, h10, vl, vl, vl, map_add]; ring⟩

/-- **A change of the layout.** -/
theorem layout_spec {new c c' : Cl} {m : Mv} (h : RightL δ two u P new c c' m) {S : St}
    (hS : Keyed (ok c) S) :
    Keyed (ok c') S ∧ Keyed (ok new) (layout m S) ∧ vl δ two u P c S = vl δ two u P c' S +
        vl δ two u P new (layout m S) := by
  refine ⟨keyed_iff.mpr fun k hk => (h k (hS.at k hk)).1, ?_, ?_⟩
  · refine keyed_iff.mpr fun k hk => ?_
    obtain ⟨k0, h1, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
    exact (h k0 (hS.at k0 h1)).2.2
  · rw [vl, Lf_congr _ fun k hk => (h k (hS.at k hk)).2.1, Lf_add]
    congr 1
    rw [vl, layout]
    generalize ev (dataAt δ u P.G) = φ
    generalize val δ two u P new = α
    clear h hS
    induction S using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
    | add S T hS hT => rw [Finsupp.mapDomain_add, map_add, map_add, hS, hT]
    | single k f => rw [Finsupp.mapDomain_single, Lf_single, Lf_single]
theorem claims_layout {new c c' : Cl} {m : Mv} (h : RightL δ two u P new c c' m) {R : List Cl}
    {L : List St} (hL : Claims R L)
    {i : ℕ} (hi : R[i]? = some c) : Claims (new :: R.set i c') (layout m (L.getD i 0) :: L) ∧
      total δ two u P R L = total δ two u P (new :: R.set i c') (layout m (L.getD i 0) :: L) := by
  obtain ⟨h1, h2, h3⟩ := claims_set (δ := δ) (two := two) (u := u) (P := P) hL hi (c' := c')
    (x := vl δ two u P new (layout m (L.getD i 0))) fun hk =>
        ⟨(layout_spec h hk).1, (layout_spec h hk).2.2⟩
  exact ⟨⟨(layout_spec h h1).2.1, h2⟩, by rw [h3, total, add_comm]⟩

/-- **The run on claims.** -/
theorem claims_run (hn : Nums δ two u P) {l : LP} {tags : List Tag} {R R' : List Cl}
    (h : runClaims P l tags R = some R') {L : List St}
    (hL : Claims R L) : Claims R' (valsL insS l L) ∧ total δ two u P R L = total δ two u P R'
        (valsL insS l L) := by
  induction l generalizing tags R L with
  | nil =>
    cases tags with
    | nil => obtain rfl := Option.some.inj h; exact ⟨hL, rfl⟩
    | cons a tags => cases h
  | st g b D n s hint tl ih =>
    cases tags with
    | nil => cases h
    | cons a tags =>
      cases a with
      | st new us =>
        rw [runClaims] at h
        split at h
        · cases h
        · rename_i ts R1 hu
          split_ifs at h with ht
          obtain ⟨h1, h2, h3⟩ := uses_spec hn hu hL
          rw [← terms_spec (g := g) ht] at h2 h3
          obtain ⟨h4, h5⟩ := ih h (L := sval insS g L s :: L) ⟨h2, h1⟩
          exact ⟨h4, by rw [h3, valsL, ← h5, total, add_comm]⟩
      | _ => cases h
  | rel i m tl ih =>
    cases tags with
    | nil => cases h
    | cons a tags =>
      cases a with
      | st new us => cases h
      | lay =>
        rw [runClaims] at h
        split at h
        · rename_i F t hi
          split_ifs at h with hc
          obtain ⟨h1, h2⟩ := claims_layout (lay_spec (δ := δ) (two := two) (u := u) (P := P) hc.1)
              hL hi
          obtain ⟨h3, h4⟩ := ih h (hc.2 ▸ h1)
          exact ⟨h3, by rw [h2, valsL, ← h4, hc.2]⟩
        · cases h
      | layC =>
        rw [runClaims] at h
        split at h
        · rename_i p J t hi
          split_ifs at h with hc
          obtain ⟨h1, h2⟩ := claims_layout (layC_spec (δ := δ) (two := two) (u := u) (P := P)
              (p := p) (J := J) hc.1) hL hi
          obtain ⟨h3, h4⟩ := ih h (hc.2 ▸ h1)
          exact ⟨h3, by rw [h2, valsL, ← h4, hc.2]⟩
        · cases h
      | lay5 =>
        rw [runClaims] at h
        split at h
        · rename_i t hi
          split_ifs at h with hc
          obtain ⟨h1, h2⟩ := claims_layout (lay5_spec (δ := δ) (two := two) (u := u) (P := P)
              (t := t)) hL hi
          obtain ⟨h3, h4⟩ := ih h (hc.2 ▸ h1)
          exact ⟨h3, by rw [h2, valsL, ← h4, hc.2]⟩
        · cases h
end QED.FourLoop.LineTrace.PackedSound
