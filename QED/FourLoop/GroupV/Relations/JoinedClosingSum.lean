/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateIdentity
public import QED.FourLoop.GroupV.Relations.ClosingRows

/-!
# Joined Closing Sum

How matching closing rows in several files gives an exact cancellation identity.
-/

@[expose] public section

open QED.DimReg.GaussCert Finset QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations

/-- The contribution of all closing rows in a single chunk. -/
private noncomputable def closeChunk (F : File) (c : ℕ) (v : ℕ → ℂ) (e : ℂ) : ℂ :=
  ∑ r ∈ range 32, mu F.T c r e * ((F.labs c)[r]?).elim 0 fun L => v (unp F.fam L)

private theorem closeChunk_map (F : File) (c : ℕ) (v : ℕ → ℂ) (e : ℂ) :
    closeChunk F c v e =
      ∑ r ∈ range 32, lam ((dat F.T c).v.sel r) e *
        ((F.labs c).map (unp F.fam))[r]?.elim 0 v := by
  refine sum_congr rfl fun r _ => ?_
  rw [List.getElem?_map, Option.elim_map]
  rfl

private theorem closeChunk_same {F J : File} {c c' : ℕ} (h : Same F J c c')
    (v : ℕ → ℂ) (e : ℂ) : closeChunk F c v e = closeChunk J c' v e := by
  rw [closeChunk_map F c, closeChunk_map J c', h.2.1, h.2.2]

private theorem closing_eq_zero {J : File} (h : J.Good)
    (ho : ∀ c < NC, ∀ y, J.info c = some y → ∃ Ls, y = .close Ls)
    (v : ℕ → ℂ) {e : ℂ} (he : e ≠ 0) : J.closing v e = 0 := by
  have hs (c : ℕ) (hc : c < NC) :=
    h.chunk c hc
  have hrows (c : ℕ) (hc : c < NC) (r : ℕ) (hr : r < 32) :
      rowSum J.T (fun L => v (unp J.fam L)) e c r =
        ((J.labs c)[r]?).elim 0 (fun L => v (unp J.fam L)) := by
    have hh := hs c hc
    cases hi : J.info c with
    | none =>
      rw [hi] at hh
      rw [none_row hh]
      simp [File.labs, hi]
    | some y =>
      obtain ⟨Ls, rfl⟩ := ho c hc y hi
      rw [hi] at hh
      simpa only [File.labs, hi, Option.map_some, Info.labs, Option.getD_some] using
        close_row hc hr hh (fun L => v (unp J.fam L)) e
  have hplaces : (allPl J.T).filter (fun p => segE J.T p.c p.g = true) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm, hE⟩ := mem_filter.mp hp
    obtain ⟨hc, hg, _, _⟩ := mem_allPl.mp hm
    have hh := hs p.c hc
    cases hi : J.info p.c with
    | none =>
      rw [hi] at hh
      rw [hh] at hg
      exact Nat.not_lt_zero _ hg
    | some y =>
      obtain ⟨Ls, rfl⟩ := ho p.c hc y hi
      rw [hi] at hh
      change closeOk 11 J.fam p.c (dat J.T p.c) Ls = true at hh
      simp only [closeOk, Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨⟨⟨⟨⟨⟨⟨hseg, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hh
      rw [hseg] at hg
      have hg0 : p.g = 0 := Nat.lt_one_iff.mp hg
      rw [segE, hseg, hg0] at hE
      exact Bool.false_ne_true hE
  calc
    J.closing v e =
        ∑ c ∈ range NC, ∑ r ∈ range 32, mu J.T c r e *
          rowSum J.T (fun L => v (unp J.fam L)) e c r := by
      exact sum_congr rfl fun c hc => sum_congr rfl fun r hr =>
        congrArg (_ * ·) (hrows c (mem_range.mp hc) r (mem_range.mp hr)).symm
    _ = 0 := by rw [cert_eq h.right _ he, hplaces, sum_empty, mul_zero]

/-- The sum of the files' closing rows and the remaining rows is zero. -/
theorem Joined.sum' {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → File} {J : κ → File}
    {φ : ι → ℕ → κ × ℕ} {R : Finset (κ × ℕ)} (h : Joined F J φ R)
    (v : ℕ → ℂ) {e : ℂ} (he : e ≠ 0) :
    (∑ i, (F i).closing v e) + restSum J R v e = 0 := by
  classical
  let D : Finset (ι × ℕ) := (univ ×ˢ range NC).filter fun x => (F x.1).labs x.2 ≠ []
  let U : Finset (κ × ℕ) := univ ×ˢ range NC
  let f : ι × ℕ → κ × ℕ := fun x => φ x.1 x.2
  have hD (x : ι × ℕ) : x ∈ D ↔ x.2 < NC ∧ (F x.1).labs x.2 ≠ [] := by
    simp only [D, mem_filter, mem_product, mem_univ, true_and, mem_range]
  have him : D.image f ⊆ U := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hc, hl⟩ := (hD x).mp hx
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (h.same x.1 x.2 hc hl).1⟩
  have hR : R ⊆ U := fun y hy =>
    mem_product.mpr ⟨mem_univ _, mem_range.mpr (h.small y hy)⟩
  have hrest (y : κ × ℕ) (hy : y ∈ U) : y ∈ R ↔ y ∉ D.image f := by
    rw [h.rest y.1 y.2 (mem_range.mp (mem_product.mp hy).2)]
    constructor
    · intro hne hmem
      obtain ⟨x, hx, heq⟩ := mem_image.mp hmem
      exact hne x.1 x.2 ((hD x).mp hx).1 ((hD x).mp hx).2 heq
    · intro hne i c hc hl heq
      exact hne (mem_image.mpr ⟨(i,c), (hD (i,c)).mpr ⟨hc, hl⟩, heq⟩)
  have hd : Disjoint (D.image f) R :=
    disjoint_left.mpr fun y hy hr => (hrest y (him hy)).mp hr hy
  have hu : D.image f ∪ R = U := by
    apply Subset.antisymm (union_subset him hR)
    intro y hy
    by_cases hh : y ∈ D.image f
    · exact mem_union_left _ hh
    · exact mem_union_right _ ((hrest y hy).mpr hh)
  have hsum : ∑ i, (F i).closing v e = ∑ y ∈ D.image f, closeChunk (J y.1) y.2 v e := by
    have hinj : Set.InjOn f D := by
      intro x hx y hy heq
      obtain ⟨hxc, hxl⟩ := (hD x).mp hx
      obtain ⟨hyc, hyl⟩ := (hD y).mp hy
      obtain ⟨h1, h2⟩ := h.inj x.1 x.2 hxc y.1 y.2 hyc hxl hyl heq
      exact Prod.ext h1 h2
    rw [sum_image hinj]
    calc
      ∑ i, (F i).closing v e = ∑ x ∈ univ ×ˢ range NC, closeChunk (F x.1) x.2 v e :=
        (sum_product' univ (range NC) (fun i c => closeChunk (F i) c v e)).symm
      _ = ∑ x ∈ D, closeChunk (F x.1) x.2 v e := by
        symm
        refine sum_subset (filter_subset _ _) fun x hx hnx => ?_
        have hx' : (F x.1).labs x.2 = [] := by
          by_contra hne
          exact hnx (mem_filter.mpr ⟨hx, hne⟩)
        simp [closeChunk, hx']
      _ = _ := sum_congr rfl fun x hx =>
        closeChunk_same (h.same x.1 x.2 ((hD x).mp hx).1 ((hD x).mp hx).2) v e
  change (∑ i, (F i).closing v e) + ∑ y ∈ R, closeChunk (J y.1) y.2 v e = 0
  rw [hsum, ← sum_union hd, hu]
  dsimp only [U]
  rw [sum_product' univ (range NC) (fun x c => closeChunk (J x) c v e)]
  exact sum_eq_zero fun x _ => closing_eq_zero (h.good x) (h.only x) v he


end QED.FourLoop.GroupV.Relations
