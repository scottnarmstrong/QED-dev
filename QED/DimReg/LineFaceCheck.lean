/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineFaceRelabel
public import QED.DimReg.LineFaceBasis
public import QED.Algebra.IBPCertSym
import QED.DimReg.ThreeLoopPolyEval

/-!
# Kernel-checkable active-face relabellings

The permutation sends target coordinates to source coordinates. Basis rows
index monomials of the target polynomial on the permuted label's active face.
The retained monomials determine both the face value and the first derivative
at the unique index of minus one, when there is one.
-/

open Filter MeasureTheory Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (Irr)

public section

namespace QED.DimReg.LineCont

open ThreeLoop

variable {N : ℕ}

/-- Keep exactly the degrees that can contribute to the value or derivative on the face. -/
@[expose] def retainLineFaceTerms (N : ℕ) (n : List ℤ) (P : NPoly) : NPoly :=
  P.filter fun t => (List.range N).all fun k =>
    decide (0 < n.getD k 0 ∨ (t.1.getD k 0 : ℤ) ≤ -(n.getD k 0))

/-- Each inactive coordinate has a term linear in it and independent of the other
inactive coordinates. -/
@[expose] def lineFaceHasLinearTerms (N : ℕ) (P : NPoly) (n : List ℤ) : Bool :=
  (List.range N).all fun i => decide (0 < n.getD i 0) ||
    P.any fun t => decide (0 < t.2) && t.1.getD i 0 == 1 && (List.range N).all fun j =>
      decide (j = i ∨ 0 < n.getD j 0 ∨ t.1.getD j 0 = 0)

/-- Check a relabelling and an affine convergence certificate on its target face. -/
@[expose] def faceRelabelOk (N : ℕ) (P P' : NPoly) (τ : List ℕ) (n : List ℤ)
    (B : List (ℕ × List ℤ)) : Bool :=
  let m := permLabel τ n
  let Q : NPoly := P.map fun t => (τ.map fun k => t.1.getD k 0, t.2)
  decide (τ.Perm (List.range N)) && decide (n.length = N) &&
    decide (∀ i : Fin N, -1 ≤ n.getD i 0) &&
    decide (∀ i j : Fin N, n.getD i 0 = -1 → n.getD j 0 = -1 → i = j) &&
    lineFaceBasisOk N P' (lineFaceActive N m) B &&
    lineFaceHasLinearTerms N P n && lineFaceHasLinearTerms N P' m &&
    decide ((retainLineFaceTerms N m Q).Perm (retainLineFaceTerms N m P'))

/-- Set to zero the coordinates at which the Mellin exponent is nonpositive. -/
def lineFacePoint (n : List ℤ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => if 0 < n.getD i 0 then x i else 0

private theorem droppedLineFaceTerm {n : List ℤ} {α : List ℕ}
    (h : ¬ (List.range N).all (fun k => decide (0 < n.getD k 0 ∨
      (α.getD k 0 : ℤ) ≤ -(n.getD k 0))) = true) :
    ∃ k : Fin N, n.getD k 0 ≤ 0 ∧ -(n.getD k 0) < (α.getD k 0 : ℤ) := by
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  push Not at h
  obtain ⟨k, hk, h1, h2⟩ := h
  exact ⟨⟨k, hk⟩, h1, h2⟩

private theorem mono_zero_at_lineFacePoint (n : List ℤ) (x : Fin N → ℝ) (α : List ℕ)
    (k : Fin N) (hk : n.getD k 0 ≤ 0) (hα : 0 < α.getD k 0) :
    mono α (lineFacePoint n x) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp only [lineFacePoint, not_lt.mpr hk, ↓reduceIte, zero_pow hα.ne']

/-- Restricting the polynomial terms preserves evaluation on the label's zero face. -/
private theorem eval_retainLineFaceTerms (n : List ℤ) (P : NPoly) (x : Fin N → ℝ) :
    (retainLineFaceTerms N n P).eval (lineFacePoint n x) = P.eval (lineFacePoint n x) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases h : (List.range N).all (fun k => decide (0 < n.getD k 0 ∨
        (t.1.getD k 0 : ℤ) ≤ -(n.getD k 0))) = true
    · simp only [retainLineFaceTerms, List.filter_cons, h, ite_true, NPoly.eval, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
    · obtain ⟨k, hk, hdeg⟩ := droppedLineFaceTerm (N := N) h
      have hpos : 0 < t.1.getD k 0 := by omega
      simp only [retainLineFaceTerms, List.filter_cons, h, NPoly.eval, List.map_cons,
        List.sum_cons, mono_zero_at_lineFacePoint n x t.1 k hk hpos, mul_zero, zero_add] at ih ⊢
      exact ih

/-- The first derivative on the face is also preserved at a label of minus one. -/
private theorem eval_diff_retainLineFaceTerms (n : List ℤ) (P : NPoly) (x : Fin N → ℝ)
    (b : Fin N) (hb : n.getD b 0 = -1) :
    ZPoly.eval (ZPoly.diff b (ZPoly.ofN (retainLineFaceTerms N n P))) (lineFacePoint n x) =
      ZPoly.eval (ZPoly.diff b (ZPoly.ofN P)) (lineFacePoint n x) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases h : (List.range N).all (fun k => decide (0 < n.getD k 0 ∨
        (t.1.getD k 0 : ℤ) ≤ -(n.getD k 0))) = true
    · simp only [retainLineFaceTerms, List.filter_cons, h, ite_true, ZPoly.ofN, ZPoly.diff,
        List.map_cons, ZPoly.eval_cons] at ih ⊢
      rw [ih]
    · obtain ⟨k, hk, hdeg⟩ := droppedLineFaceTerm (N := N) h
      have hpos : 0 < (subExp t.1 (unitExp b)).getD k 0 := by
        rw [getD_subExp, ZPoly.getD_unitExp]
        split_ifs with hkb
        · have e : k = b := Fin.ext hkb
          subst k
          omega
        · omega
      simp only [retainLineFaceTerms, List.filter_cons, h, ZPoly.ofN, ZPoly.diff,
        List.map_cons, ZPoly.eval_cons, mono_zero_at_lineFacePoint n x _ k hk hpos, mul_zero,
        zero_add] at ih ⊢
      exact ih

private theorem eq_of_getD {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem lineFace_perm {τ : List ℕ} (hσ : τ.Perm (List.range N)) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin N, (σ i).val = τ.getD i 0 := by
  have hl : τ.length = N := by simpa only [List.length_range] using hσ.length_eq
  have hn := hσ.nodup_iff.mpr (List.nodup_range)
  let a (i : Fin N) : Fin N :=
    ⟨τ.getD i 0, by
      have hi : i.val < τ.length := by rw [hl]; exact i.isLt
      rw [eq_of_getD _ _ _ hi]
      exact List.mem_range.mp (hσ.mem_iff.mp (List.getElem_mem hi))⟩
  have ha : Function.Injective a := by
    intro i j h
    have hi : i.val < τ.length := by rw [hl]; exact i.isLt
    have hj : j.val < τ.length := by rw [hl]; exact j.isLt
    have h' := congrArg Fin.val h
    change τ.getD i 0 = τ.getD j 0 at h'
    rw [eq_of_getD _ _ _ hi, eq_of_getD _ _ _ hj] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hn).1 h')
  classical
  exact ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha), fun _ => rfl⟩

private theorem toVec_permLabel_lineFace (σ : Equiv.Perm (Fin N)) (s : List ℕ) (n : List ℤ)
    (hs : s.length = N) (he : ∀ i : Fin N, (σ i).val = s.getD i 0) :
    toVec N (permLabel s n) = toVec N n ∘ σ := by
  funext i
  have hi : i.val < s.length := by rw [hs]; exact i.isLt
  have hm : i.val < (permLabel s n).length := by simpa [permLabel] using hi
  simp only [toVec, Function.comp_apply, he, eq_of_getD _ _ _ hi, eq_of_getD _ _ _ hm]
  simp only [permLabel, List.getElem_map]

private theorem lineFace_linear_witness (P : NPoly) (n : List ℤ)
    (hn : lineFaceHasLinearTerms N P n = true) {M : ℕ} (g : Fin M ↪ Fin N)
    (hg : ∀ j, j ∈ Set.range g ↔ 0 < n.getD j 0) :
    ∀ j ∉ Set.range g, ∃ t ∈ P, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0 := by
  intro j hj
  have h := List.all_eq_true.mp hn j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true] at h
  obtain ⟨t, ht, ⟨hp, h1⟩, h0⟩ := h.resolve_left (mt (hg j).2 hj)
  refine ⟨t, ht, hp, h1, fun i hi hij => ?_⟩
  have H := h0 i.val (List.mem_range.mpr i.isLt)
  exact (H.resolve_left (fun h => hij (Fin.ext h))).resolve_left (mt (hg i).2 hi)

private theorem lineFacePoint_eq_zeroExtend (n : List ℤ) {M : ℕ} (g : Fin M ↪ Fin N)
    (hg : ∀ j, j ∈ Set.range g ↔ 0 < n.getD j 0) (x : Fin M → ℝ) :
    lineFacePoint n (mellinZeroExtend g x) = mellinZeroExtend g x := by
  funext j
  unfold lineFacePoint
  by_cases hj : 0 < n.getD j 0
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, mellinZeroExtend_off g x (mt (hg j).1 hj)]

private theorem eval_lineFace_permute (P : NPoly) (τ : List ℕ) (σ : Equiv.Perm (Fin N))
    (hτ : τ.length = N) (hσ : ∀ i : Fin N, (σ i).val = τ.getD i 0) (y : Fin N → ℝ) :
    NPoly.eval (P.map fun t => (τ.map fun k => t.1.getD k 0, t.2)) y =
      P.eval (y ∘ σ.symm) := by
  simp only [NPoly.eval, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply]
  congr 1
  unfold mono
  rw [← Equiv.prod_comp σ.symm (fun j => y j ^ (τ.map fun k => t.1.getD k 0).getD j 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hi : (σ.symm j).val < τ.length := by rw [hτ]; exact (σ.symm j).isLt
  have hm : (σ.symm j).val < (τ.map fun k => t.1.getD k 0).length := by simpa using hi
  rw [eq_of_getD _ _ _ hm, List.getElem_map, ← eq_of_getD _ _ 0 hi, ← hσ,
    Equiv.apply_symm_apply]
  rfl

private theorem update_comp_lineFace_perm (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ)
    (i : Fin N) (t : ℝ) :
    Function.update y i t ∘ σ.symm = Function.update (y ∘ σ.symm) (σ i) t := by
  funext j
  by_cases hj : j = σ i
  · subst j
    simp
  · have hi : σ.symm j ≠ i := fun e => hj (by simpa using congrArg σ e)
    simp only [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hi]

private theorem diff_lineFace_ofN (P : NPoly) (x : Fin N → ℝ) (i : Fin N) :
    MvPolynomial.eval x (MvPolynomial.pderiv i P.toMv) =
      ZPoly.eval (ZPoly.diff i (ZPoly.ofN P)) x := by
  have h := hasDerivAt_eval_update P.toMv x i (x i)
  simp only [NPoly.eval_toMv, Function.update_eq_self] at h
  exact h.unique (by simpa only [ZPoly.eval_ofN] using
    ZPoly.hasDerivAt_eval_update (ZPoly.ofN P) x i)

private theorem diff_lineFace_permute (P : NPoly) (τ : List ℕ) (σ : Equiv.Perm (Fin N))
    (hτ : τ.length = N) (hσ : ∀ i : Fin N, (σ i).val = τ.getD i 0)
    (y : Fin N → ℝ) (i : Fin N) :
    ZPoly.eval (ZPoly.diff i (ZPoly.ofN (P.map fun t => (τ.map fun k => t.1.getD k 0, t.2)))) y =
      ZPoly.eval (ZPoly.diff (σ i) (ZPoly.ofN P)) (y ∘ σ.symm) := by
  let Q : NPoly := P.map fun t => (τ.map fun k => t.1.getD k 0, t.2)
  have H := ZPoly.hasDerivAt_eval_update (ZPoly.ofN Q) y i
  have G := ZPoly.hasDerivAt_eval_update (ZPoly.ofN P) (y ∘ σ.symm) (σ i)
  simp only [ZPoly.eval_ofN, Q, eval_lineFace_permute P τ σ hτ hσ, update_comp_lineFace_perm] at H
  exact H.unique (by simpa only [ZPoly.eval_ofN, Function.comp_apply, Equiv.symm_apply_apply]
    using G)

private theorem zeroExtend_trans_lineFace_perm {M : ℕ} (g : Fin M ↪ Fin N)
    (σ : Equiv.Perm (Fin N)) (x : Fin M → ℝ) :
    mellinZeroExtend (g.trans σ.toEmbedding) x = mellinZeroExtend g x ∘ σ.symm := by
  funext j
  obtain ⟨i, rfl⟩ := σ.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  by_cases hi : i ∈ Set.range g
  · obtain ⟨a, rfl⟩ := hi
    exact (mellinZeroExtend_apply (g.trans σ.toEmbedding) x a).trans
      (mellinZeroExtend_apply g x a).symm
  · rw [mellinZeroExtend_off g _ hi, mellinZeroExtend_off]
    rintro ⟨a, ha⟩
    exact hi ⟨a, σ.injective ha⟩

/-- A checked face relabelling preserves the continued values of two families. -/
theorem LineFamily.val_permLabel_of_faceCheck (F F' : LineFamily N) (hLp : F.Lp = F'.Lp)
    (P P' : NPoly) (hP : F.S.G = P) (hP' : F'.S.G = P') (τ : List ℕ) (n : List ℤ)
    (B : List (ℕ × List ℤ)) (hchk : faceRelabelOk N P P' τ n B = true) {d : ℂ} (hd : Irr d) :
    F'.val (toVec N (permLabel τ n)) d = F.val (toVec N n) d := by
  classical
  let m := permLabel τ n
  let Q : NPoly := P.map fun t => (τ.map fun k => t.1.getD k 0, t.2)
  simp only [faceRelabelOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, _⟩, hmin⟩, huniq⟩, hB⟩, hlin⟩, hlin'⟩, hretain⟩ := hchk
  have hτ : τ.length = N := hp.length_eq.trans List.length_range
  obtain ⟨σ, hσ⟩ := lineFace_perm hp
  have hm : toVec N m = toVec N n ∘ σ := toVec_permLabel_lineFace σ τ n hτ hσ
  obtain ⟨b, hb⟩ : ∃ b : Option (Fin N), ∀ i, toVec N n i = -1 ↔ b = some i := by
    by_cases h : ∃ i, toVec N n i = -1
    · obtain ⟨i, hi⟩ := h
      exact ⟨some i, fun j => ⟨fun hj => congrArg some (huniq i j hi hj),
        fun hj => Option.some.inj hj ▸ hi⟩⟩
    · exact ⟨none, fun i => iff_of_false (fun hi => h ⟨i, hi⟩) (by simp)⟩
  let b' := b.map σ.symm
  have hb' (i : Fin N) : toVec N m i = -1 ↔ b' = some i := by
    rw [hm, Function.comp_apply, hb (σ i)]
    cases b with
    | none => simp [b']
    | some j =>
      simp only [b', Option.map_some, Option.some.injEq]
      exact ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => σ.symm_apply_eq.mp h⟩
  have hii : b.isSome = b'.isSome := by cases b <;> rfl
  let A := {i : Fin N // 0 < toVec N m i}
  let M := Fintype.card A
  let e : Fin M ≃ A := (Fintype.equivFin A).symm
  let g' := e.toEmbedding.trans (Function.Embedding.subtype _)
  let g := g'.trans σ.toEmbedding
  have ha' (i : Fin N) : i ∈ Set.range g' ↔ 0 < toVec N m i := by
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).property
    · intro hi
      exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  have ha (i : Fin N) : i ∈ Set.range g ↔ 0 < toVec N n i := by
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [← show toVec N m j = toVec N n (σ j) from congrFun hm j, ← ha']
    exact ⟨fun ⟨a, h⟩ => ⟨a, σ.injective h⟩, fun ⟨a, h⟩ => ⟨a, congrArg σ h⟩⟩
  have hactive (i : Fin N) : i.val ∈ lineFaceActive N m ↔ i ∈ Set.range g' := by
    simp [lineFaceActive, ha', toVec, i.isLt]
  have hkeep : (retainLineFaceTerms N m Q).Perm (retainLineFaceTerms N m P') := hretain
  have hface (x : Fin M → ℝ) : P.eval (mellinZeroExtend g x) = P'.eval (mellinZeroExtend g' x) := by
    rw [zeroExtend_trans_lineFace_perm, ← eval_lineFace_permute P τ σ hτ hσ]
    change Q.eval (mellinZeroExtend g' x) = _
    rw [← lineFacePoint_eq_zeroExtend m g' ha', ← eval_retainLineFaceTerms,
      ← eval_retainLineFaceTerms m P']
    exact (hkeep.map _).sum_eq
  have hjet (i i' : Fin N) (hi : b = some i) (hi' : b' = some i') (x : Fin M → ℝ) :
      MvPolynomial.eval (mellinZeroExtend g x) (MvPolynomial.pderiv i P.toMv) =
        MvPolynomial.eval (mellinZeroExtend g' x) (MvPolynomial.pderiv i' P'.toMv) := by
    have hei : σ i' = i := by
      have hh : σ.symm i = i' := by simpa [b', hi] using hi'
      exact (σ.symm_apply_eq.mp hh).symm
    rw [diff_lineFace_ofN, diff_lineFace_ofN, zeroExtend_trans_lineFace_perm, ← hei,
      ← diff_lineFace_permute P τ σ hτ hσ]
    change ZPoly.eval (ZPoly.diff i' (ZPoly.ofN Q)) (mellinZeroExtend g' x) = _
    have hni' := (hb' i').mpr hi'
    rw [← lineFacePoint_eq_zeroExtend m g' ha', ← eval_diff_retainLineFaceTerms m Q _ i' hni',
      ← eval_diff_retainLineFaceTerms m P' _ i' hni']
    exact (((hkeep.map _).map _).map _).sum_eq
  symm
  refine F.val_eq_of_face F' hLp (toVec N n) (toVec N m) b b' hmin hb
    (fun i => by rw [hm]; exact hmin (σ i)) hb' hii g g' ha ha'
    (fun i => (congrFun hm (g' i)).symm) (fun x _ => ?_) (fun i i' hi hi' x _ => ?_)
    (fun x hx => ?_) (by rw [hP]; exact lineFace_linear_witness P n hlin g ha)
    (by rw [hP']; exact lineFace_linear_witness P' m hlin' g' ha')
    (fun i => lineFaceBasisSlope P' B (g' i)) (lineFaceBasisDim N B)
    (lineFaceBasisDim_pos hB) (fun c s => ?_) hd
  · rw [hP, hP']; exact hface x
  · rw [hP, hP']; exact hjet i i' hi hi' x
  · rw [hP, hface]; exact lineFaceBasis_eval_pos hB g' hactive x hx
  · rw [hP]
    filter_upwards [eventually_integrableOn_of_lineFaceBasis P' _ B hB g' hactive _
      (measurable_mellinZeroExtend g')
      (fun x hx => mellinZeroExtend_nonneg g' (fun i => (mem_posOrthant.mp hx i).le))
      (mellinZeroExtend_apply g') c s] with l hl
    apply (integrableOn_congr_fun _ (measurableSet_posOrthant M)).mp hl
    intro x _
    simp only [hface]

/-- A checked entry supplies the corresponding symmetry of the continued value. -/
theorem LineFamily.symHoldsAt_val_of_faceCheck {fam : Family} (F : LineFamily fam.nProp)
    (P : NPoly) (hP : F.S.G = P) (τ : List ℕ) (n : List ℤ) (B : List (ℕ × List ℤ))
    (hchk : faceRelabelOk fam.nProp P P τ n B = true) {d : ℂ} (hd : Irr d) :
    fam.SymHoldsAt F.val d τ n :=
  F.val_permLabel_of_faceCheck F rfl P P hP hP τ n B hchk hd

/-- A single list check supplies all the symmetry entries used by a certificate. -/
theorem LineFamily.symHoldsAt_val_list_of_faceCheck {fam : Family} (F : LineFamily fam.nProp)
    (P : NPoly) (hP : F.S.G = P) (L : List (List ℕ × List ℤ))
    (B : List ℕ × List ℤ → List (ℕ × List ℤ))
    (hchk : L.all (fun p => faceRelabelOk fam.nProp P P p.1 p.2 (B p)) = true)
    {d : ℂ} (hd : Irr d) :
    ∀ p ∈ L, fam.SymHoldsAt F.val d p.1 p.2 :=
  fun p hp => F.symHoldsAt_val_of_faceCheck P hP p.1 p.2 (B p) (List.all_eq_true.mp hchk p hp) hd

end QED.DimReg.LineCont

end
