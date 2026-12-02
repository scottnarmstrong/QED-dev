/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinPolyConv

/-!
# Reduction to the active Mellin variables

Once the inactive exponents have been shifted to one, each of their
derivatives gives a boundary term. The retained derivative word gives the
jet of the polynomial power on the active face.
-/

@[expose] public section

open Complex Filter MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe eventually_list)

namespace QED.DimReg.ThreeLoop

variable {N M : ℕ}

/-- The coordinates added after the active prefix, in the order of the embedding. -/
def mellinFaceWord (K : ℕ) (f : Fin (M + K) ↪ Fin N) : List (Fin N) :=
  match K with
  | 0 => []
  | k + 1 => mellinFaceWord k (Fin.castSuccEmb.trans f) ++ [f (Fin.last (M + k))]

theorem length_mellinFaceWord (K : ℕ) (f : Fin (M + K) ↪ Fin N) :
    (mellinFaceWord K f).length = K := by
  induction K with
  | zero => rfl
  | succ k ih => simp only [mellinFaceWord, List.length_append, List.length_singleton, ih]

theorem count_mellinFaceWord (K : ℕ) (f : Fin (M + K) ↪ Fin N) (j : Fin N) :
    (mellinFaceWord K f).count j =
      if j ∈ Set.range f ∧ j ∉ Set.range (mellinActiveEmb K f) then 1 else 0 := by
  classical
  induction K with
  | zero => simp [mellinFaceWord, mellinActiveEmb]
  | succ k ih =>
    let f' := Fin.castSuccEmb.trans f
    let i := f (Fin.last (M + k))
    have hi : i ∉ Set.range f' := by
      rintro ⟨b, hb⟩
      exact Fin.castSucc_ne_last b (f.injective hb)
    have hsub : Set.range (mellinActiveEmb k f') ⊆ Set.range f' := by
      rintro _ ⟨b, rfl⟩
      exact ⟨Fin.castLE (Nat.le_add_right M k) b, rfl⟩
    have hr : Set.range f = Set.range f' ∪ {i} := by
      ext a
      constructor
      · rintro ⟨b, rfl⟩
        induction b using Fin.lastCases with
        | last => exact Or.inr rfl
        | cast b => exact Or.inl ⟨b, rfl⟩
      · rintro (⟨b, rfl⟩ | he)
        · exact ⟨b.castSucc, rfl⟩
        · exact ⟨Fin.last (M + k), he.symm⟩
    change (mellinFaceWord k f' ++ [i]).count j = _
    rw [List.count_append, ih]
    simp only [hr, mellinActiveEmb_succ]
    by_cases h : j = i
    · subst j
      have hia : i ∉ Set.range (mellinActiveEmb k f') := fun h => hi (hsub h)
      change _ = (if i ∈ Set.range f' ∪ {i} ∧ i ∉ Set.range (mellinActiveEmb k f') then 1 else 0)
      simp only [hi, hia, not_false_eq_true, false_and, List.count_singleton,
        beq_self_eq_true, ↓reduceIte, zero_add, Set.mem_union, Set.mem_singleton_iff,
        or_true, and_self]
    · change _ = (if j ∈ Set.range f' ∪ {i} ∧ j ∉ Set.range (mellinActiveEmb k f') then 1 else 0)
      simp [h, Ne.symm h]

/-- Every monomial of a weighted derivative on the face converges along the
active contour once the inactive Mellin exponents are positive constants. -/
theorem eventually_lpConvergent_nPoly_linear_face
    (P : NPoly) (g : Fin M ↪ Fin N)
    (hp : ∀ x ∈ posOrthant M, 0 < P.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ P, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (v : Fin N → ℕ) (hv : ∀ j ∉ Set.range g, v j = 0) {h : ℕ} (hh : 0 < h)
    (hbase : ∀ (b : Fin M → ℝ) (c : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (v (g i) : ℝ) * l.re - 1)) *
        P.eval (mellinZeroExtend g x) ^ (-(c + h * l.re))) (posOrthant M))
    (K : ℕ) (f : Fin (M + K) ↪ Fin N) (hg : g = mellinActiveEmb K f)
    (n : Fin (M + K) → ℤ) (d : ℂ) (hn : ∀ i, M ≤ i.val → 0 < n i) :
    ∀ᶠ l in atRe, LPConvergent (fun x => P.eval (mellinZeroExtend f x))
      (lineNu (v ∘ f) n l) (lineD h d l) := by
  have H := eventually_integrableOn_of_nPoly_linear_faces P g hp hlin
    (fun j => (v j : ℝ)) (fun j hj => by rw [hv j hj]; norm_num)
    (show (0 : ℝ) < h by exact_mod_cast hh) hbase K f hg (fun i => (n i : ℝ)) (d.re / 2)
    (fun i hi => by exact_mod_cast hn i hi)
  have he (l : ℂ) : (lineD h d l).re / 2 = d.re / 2 + h * l.re := by
    simp only [lineD, add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im,
      mul_zero, sub_zero]
    rw [mul_im, natCast_im, im_ofNat, mul_zero, zero_mul, add_zero]
    ring
  filter_upwards [H] with l hl
  rw [lpConvergent_iff_re (measurable_nPoly_at_zeroExtend P f) (fun x hx =>
    nPoly_eval_mellinZeroExtend_pos P K f (hg ▸ hp) x
      (fun i => (mem_posOrthant.mp hx i).le) (fun i _ => mem_posOrthant.mp hx i)), he]
  simpa only [lineNu, Function.comp_apply, add_re, mul_re, intCast_re, natCast_re, natCast_im,
    zero_mul, sub_zero] using hl

private theorem eventually_integrableOn_nPoly_linear_face_deriv
    (P : NPoly) (g : Fin M ↪ Fin N)
    (hp : ∀ x ∈ posOrthant M, 0 < P.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ P, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (v : Fin N → ℕ) (hv : ∀ j ∉ Set.range g, v j = 0) {h : ℕ} (hh : 0 < h)
    (hbase : ∀ (b : Fin M → ℝ) (c : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (v (g i) : ℝ) * l.re - 1)) *
        P.eval (mellinZeroExtend g x) ^ (-(c + h * l.re))) (posOrthant M))
    (K : ℕ) (f : Fin (M + K) ↪ Fin N) (hg : g = mellinActiveEmb K f)
    (n : Fin N → ℤ) (d : ℂ) (hn : ∀ j ∉ Set.range g, 0 < n j)
    (w : List (Fin N)) :
    ∀ᶠ l in atRe, IntegrableOn (fun x => mellinWeightIter (lineNu (v ∘ f) (n ∘ f) l) x *
      powFamily P.toMv id w (lineD h d l / 2) (mellinZeroExtend f x))
      (posOrthant (M + K)) := by
  classical
  let L := powTerms (P.toMv (N := N)) id w
  have hC (t : PowTerm N) (α : Fin N →₀ ℕ) := eventually_lpConvergent_nPoly_linear_face
    P g hp hlin v hv hh hbase K f hg (fun i => n (f i) + (α (f i) : ℤ)) (d + 2 * t.j)
    (fun i hi => by
      have ht : f i ∉ Set.range g := by
        rw [hg]
        rintro ⟨j, hj⟩
        have he := congrArg Fin.val (f.injective hj)
        exact (not_lt.mpr hi) (he ▸ j.isLt)
      linarith [hn (f i) ht, Int.natCast_nonneg (α (f i))])
  have he := eventually_list L fun t =>
    (eventually_all_finite t.Q.support.finite_toSet).2 fun α _ => hC t α
  filter_upwards [he] with l hl
  refine integrableOn_mellinWeight_powFamily_slice _ id w _ f _ fun t ht α hα => ?_
  have hd : 2 * (lineD h d l / 2) + 2 * t.j = lineD h (d + 2 * t.j) l := by
    unfold lineD
    ring
  have hν :
      natShift (lineNu (v ∘ f) (n ∘ f) l) (fun i => α (f i)) =
        lineNu (v ∘ f) (fun i => n (f i) + (α (f i) : ℤ)) l := by
    funext i
    simp only [lineNu, natShift, Function.comp_apply, Int.cast_add, Int.cast_natCast]
    ring
  simpa only [NPoly.eval_toMv, id, hd, hν] using hl t ht α hα

/-- On the active contour, integrate the derivatives in all the inactive
variables. The prescribed jet remains under the active Mellin integral. -/
theorem eventually_integral_nPoly_linear_face_deriv
    (P : NPoly) (g : Fin M ↪ Fin N)
    (hp : ∀ x ∈ posOrthant M, 0 < P.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ P, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (v : Fin N → ℕ) (hv : ∀ j ∉ Set.range g, v j = 0) {h : ℕ} (hh : 0 < h)
    (hbase : ∀ (b : Fin M → ℝ) (c : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (v (g i) : ℝ) * l.re - 1)) *
        P.eval (mellinZeroExtend g x) ^ (-(c + h * l.re))) (posOrthant M))
    (K : ℕ) (f : Fin (M + K) ↪ Fin N) (hg : g = mellinActiveEmb K f)
    (n : Fin N → ℤ) (d : ℂ) (hn : ∀ j ∉ Set.range g, n j = 1)
    (w : List (Fin N)) :
    ∀ᶠ l in atRe,
      (∫ x in posOrthant (M + K), mellinWeightIter (lineNu (v ∘ f) (n ∘ f) l) x *
        powFamily P.toMv id (w ++ mellinFaceWord K f) (lineD h d l / 2)
          (mellinZeroExtend f x)) =
      (-1 : ℂ) ^ K * ∫ x in posOrthant M, mellinWeightIter (lineNu (v ∘ g) (n ∘ g) l) x *
        powFamily P.toMv id w (lineD h d l / 2) (mellinZeroExtend g x) := by
  induction K with
  | zero =>
    subst g
    simp only [mellinFaceWord, List.append_nil, pow_zero, one_mul]
    exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    let f' : Fin (M + k) ↪ Fin N := Fin.castSuccEmb.trans f
    have hg' : g = mellinActiveEmb k f' := hg.trans (mellinActiveEmb_succ k f)
    let w' := w ++ mellinFaceWord k f'
    let j := f (Fin.last (M + k))
    have hj : j ∉ Set.range g := by
      rw [hg]
      rintro ⟨i, hi⟩
      have he := congrArg Fin.val (f.injective hi)
      change i.val = M + k at he
      omega
    have hn' (i : Fin N) (hi : i ∉ Set.range g) : 0 < n i := by rw [hn i hi]; decide
    have hC (u : List (Fin N)) := eventually_integrableOn_nPoly_linear_face_deriv
      P g hp hlin v hv hh hbase (k + 1) f hg n d hn' u
    filter_upwards [ih f' hg', hC w', hC (w' ++ [j])] with l hl h1 h2
    have hν : lineNu (v ∘ f) (n ∘ f) l = Fin.snoc (lineNu (v ∘ f') (n ∘ f') l) 1 := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        change lineNu (v ∘ f) (n ∘ f) l (Fin.last (M + k)) = _
        rw [Fin.snoc_last]
        simp only [lineNu, Function.comp_apply, ← show j = f (Fin.last (M + k)) from rfl,
          hv j hj, hn j hj, Nat.cast_zero, Int.cast_one, zero_mul, add_zero]
      | cast i =>
        rw [Fin.snoc_castSucc]
        rfl
    have H := integral_mellinWeight_powFamily_last (M := M + k) (P.toMv (N := N)) id
      (lineD h d l / 2) w' f (lineNu (v ∘ f') (n ∘ f') l) (fun x hx t ht => by
        rw [NPoly.eval_toMv]
        apply nPoly_eval_mellinZeroExtend_pos (M := M) P (k + 1) f (hg ▸ hp)
        · intro i
          induction i using Fin.lastCases with
          | last =>
            change 0 ≤ (Fin.snoc x t : Fin (M + k + 1) → ℝ) (Fin.last (M + k))
            rwa [Fin.snoc_last]
          | cast i => simpa only [Fin.snoc_castSucc] using (mem_posOrthant.mp hx i).le
        · intro i hi
          induction i using Fin.lastCases with
          | last => change M + k < M at hi; omega
          | cast i => simpa only [Fin.snoc_castSucc] using mem_posOrthant.mp hx i)
      (by
        intro u hu
        rw [← hν]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact h1
        · exact h2)
    rw [← hν] at H
    change (∫ x in posOrthant (M + k + 1), _) = _
    rw [show w ++ mellinFaceWord (k + 1) f = w' ++ [j] by
      rw [mellinFaceWord, ← List.append_assoc], H]
    change -(∫ x in posOrthant (M + k), mellinWeightIter (lineNu (v ∘ f') (n ∘ f') l) x *
      powFamily P.toMv id (w ++ mellinFaceWord k f') (lineD h d l / 2)
        (mellinZeroExtend f' x)) = _
    rw [hl, pow_succ]
    ring

end QED.DimReg.ThreeLoop
