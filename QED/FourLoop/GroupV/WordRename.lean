/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Words
public import QED.DimReg.FormalTraceList
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# New names for the photons of a word

The integral of a word with `n` photons does not change if its photons get new names in a larger set
of photons (`wordIntegral_rename`): the quadratic form gets a unit block for the photons that do not
occur, and the names of the indices in the trace are changed by an injective map.
-/

@[expose] public section

open QED.DimReg.FormalTrace MeasureTheory
open QED.DimReg.DilVal
open QED.FourLoop.ProperTime (pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- New names of the photons of a point. -/
def Point.rename {n m : ℕ} (f : Fin n → Fin m) : Point n → Point m
  | .photon i => .photon (f i)
  | .external => .external
  | .unit => .unit
  | .transfer => .transfer

variable {n m : ℕ}

/-- Renaming points is injective because their photon labels are embedded. -/
private theorem pt_rename_injective (f : Fin n ↪ Fin m) : Function.Injective (Point.rename f) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Point.rename, f.injective.eq_iff]

/-- A word has the same number of gaps after renaming. -/
private theorem lineCount_rename (f : Fin n ↪ Fin m) (v : List (Point n)) :
    lineCount v = lineCount (v.map (Point.rename f)) := by
  simp [lineCount]

/-- Identify the gaps at the same positions in the two words. -/
private def lineEquiv (f : Fin n ↪ Fin m) (v : List (Point n)) :
    Fin (lineCount v) ≃ Fin (lineCount (v.map (Point.rename f))) :=
  finCongr (lineCount_rename f v)

/-- The gap equivalence preserves the numerical position. -/
@[simp] private theorem lineEquiv_val (f : Fin n ↪ Fin m) (v : List (Point n))
    (e : Fin (lineCount v)) : (lineEquiv f v e).val = e.val := rfl

/-- No point of the renamed word uses a photon outside the embedding. -/
private theorem photon_absent (f : Fin n ↪ Fin m) (v : List (Point n)) {j : Fin m}
    (hj : j ∉ Set.range f) : Point.photon j ∉ v.map (Point.rename f) := by
  rintro h
  obtain ⟨p, _, hpt⟩ := List.mem_map.mp h
  cases p with
  | photon i => exact hj ⟨i, Point.photon.inj hpt⟩
  | external | unit | transfer => cases hpt

/-- The prefix count is preserved at each embedded photon. -/
private theorem lineVector_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (e : ℕ) (i : Fin n) :
    lineVector (v.map (Point.rename f)) e (f i) = lineVector v e i := by
  have hc := List.count_map_of_injective (v.take (e + 1)) (Point.rename f)
    (pt_rename_injective f) (Point.photon i)
  change ((v.take (e + 1)).map (Point.rename f)).count (Point.photon (f i)) = _ at hc
  rw [List.map_take] at hc
  simp [lineVector, photonsOver, hc]

/-- Outside the embedding, every row is zero. -/
private theorem lineVector_rename_outside (f : Fin n ↪ Fin m) (v : List (Point n)) (e : ℕ)
    {j : Fin m} (hj : j ∉ Set.range f) : lineVector (v.map (Point.rename f)) e j = 0 := by
  have htake : Point.photon j ∉ (v.map (Point.rename f)).take (e + 1) :=
    fun h => photon_absent f v hj (List.mem_of_mem_take h)
  simp [lineVector, photonsOver, List.count_eq_zero_of_not_mem htake]

/-- The Gaussian time at an embedded photon equals the pulled-back time. -/
private theorem time_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (t : Fin m → ℝ)
    (i : Fin n) : photonTime (v.map (Point.rename f)) t (f i) = photonTime v (fun j => t (f j)) i :=
        by
  have hm := List.mem_map_of_injective (pt_rename_injective f) (a := Point.photon i) (l := v)
  change Point.photon (f i) ∈ v.map (Point.rename f) ↔ _ at hm
  simp [photonTime, hm]

/-- Separate embedded photon coordinates from the complementary coordinates. -/
private def photonCoords (f : Fin n ↪ Fin m) :
    Fin n ⊕ {j : Fin m // j ∉ Set.range f} ≃ Fin m :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range f))

/-- The first block is indexed by the original photons. -/
@[simp] private theorem photonCoords_inl (f : Fin n ↪ Fin m) (i : Fin n) :
    photonCoords f (.inl i) = f i := rfl

/-- The second block is indexed by the complementary photons. -/
@[simp] private theorem photonCoords_inr (f : Fin n ↪ Fin m)
    (j : {j : Fin m // j ∉ Set.range f}) : photonCoords f (.inr j) = j.val := rfl

/-- The entries of the quadratic form are a diagonal time plus a sum of row products. -/
private theorem gram_entry (v : List (Point n)) (t : Fin n → ℝ)
    (s : Fin (lineCount v) → ℝ) (i j : Fin n) :
    gram v t s i j = (if i = j then photonTime v t i else 0) +
      ∑ e : Fin (lineCount v), s e * (lineVector v e i * lineVector v e j) := by
  simp only [gram, Matrix.add_apply, Matrix.diagonal_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- The renamed quadratic form is the original form with an identity block adjoined. -/
private theorem gram_rename_blocks (f : Fin n ↪ Fin m) (v : List (Point n))
    (t : Fin m → ℝ) (s : Fin (lineCount v) → ℝ) :
    Matrix.reindex (photonCoords f).symm (photonCoords f).symm
      (gram (v.map (Point.rename f)) t (s ∘ (lineEquiv f v).symm)) =
      Matrix.fromBlocks (gram v (fun i => t (f i)) s) 0 0 1 := by
  ext i j
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp only [photonCoords_inl, Matrix.fromBlocks_apply₁₁, gram_entry,
      f.injective.eq_iff, time_rename]
    congr 1
    symm
    refine Fintype.sum_equiv (lineEquiv f v) _ _ (fun e => ?_)
    simp [lineVector_rename]
  · have hij : f i ≠ j.val := fun h => j.property ⟨i, h⟩
    simp [gram_entry, hij, lineVector_rename_outside f v _ j.property]
  · have hij : i.val ≠ f j := fun h => i.property ⟨j, h.symm⟩
    simp [gram_entry, hij, lineVector_rename_outside f v _ i.property]
  · simp [gram_entry, lineVector_rename_outside f v _ i.property, photonTime,
      photon_absent f v i.property, Matrix.one_apply, Subtype.ext_iff]

/-- The complementary identity block contributes determinant one. -/
private theorem det_gram_rename (f : Fin n ↪ Fin m) (v : List (Point n))
    (t : Fin m → ℝ) (s : Fin (lineCount v) → ℝ) :
    (gram (v.map (Point.rename f)) t (s ∘ (lineEquiv f v).symm)).det =
      (gram v (fun i => t (f i)) s).det := by
  rw [← Matrix.det_reindex_self (photonCoords f).symm, gram_rename_blocks,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Adjoining an identity block preserves the inverse entries in the first block. -/
private theorem inv_blocks_inl {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : Matrix ι ι ℝ) (i j : ι) :
    (Matrix.fromBlocks B 0 0 (1 : Matrix κ κ ℝ))⁻¹ (.inl i) (.inl j) = B⁻¹ i j := by
  by_cases h : IsUnit B.det
  · rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff B 0 1
      (iff_of_true ((Matrix.isUnit_iff_isUnit_det B).mpr h) isUnit_one)]
    rfl
  · have hblock : ¬IsUnit (Matrix.fromBlocks B 0 0 (1 : Matrix κ κ ℝ)).det := by
      rwa [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hblock, Matrix.nonsing_inv_apply_not_isUnit _ h]
    rfl

/-- The inverse covariance on embedded photons agrees even for a singular form. -/
private theorem inv_gram_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (t : Fin m → ℝ)
    (s : Fin (lineCount v) → ℝ) (i j : Fin n) :
    (gram (v.map (Point.rename f)) t (s ∘ (lineEquiv f v).symm))⁻¹ (f i) (f j) =
      (gram v (fun i => t (f i)) s)⁻¹ i j := by
  have h := congrArg (fun B => B⁻¹) (gram_rename_blocks f v t s)
  simp only [Matrix.inv_reindex] at h
  exact (congrFun (congrFun h (.inl i)) (.inl j)).trans (inv_blocks_inl _ i j)

/-- A sum of a function supported on embedded photons equals its pulled-back sum. -/
private theorem sum_photon_range (f : Fin n ↪ Fin m) (g : Fin m → ℝ)
    (hg : ∀ i, i ∉ Set.range f → g i = 0) :
    ∑ j, g j = ∑ i, g (f i) := by
  rw [← (photonCoords f).sum_comp g, Fintype.sum_sum_type]
  have hzero (j : {j : Fin m // j ∉ Set.range f}) : g j.val = 0 := hg j j.property
  simp [hzero]

/-- Covariance pairings of vectors supported on the embedding are preserved. -/
private theorem gramInv_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (t : Fin m → ℝ)
    (s : Fin (lineCount v) → ℝ) (a b : Fin m → ℝ)
    (ha : ∀ j, j ∉ Set.range f → a j = 0) (hb : ∀ j, j ∉ Set.range f → b j = 0) :
    gramInv (v.map (Point.rename f)) t (s ∘ (lineEquiv f v).symm) a b =
      gramInv v (fun i => t (f i)) s (a ∘ f) (b ∘ f) := by
  unfold gramInv Matrix.mulVec dotProduct
  rw [sum_photon_range f _ (fun j hj => by rw [ha j hj, zero_mul])]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change a (f i) * _ = a (f i) * _
  congr 1
  dsimp only
  rw [sum_photon_range f _ (fun j hj => by rw [hb j hj, mul_zero])]
  exact Finset.sum_congr rfl (fun j _ => by rw [inv_gram_rename]; rfl)

/-- The source at an embedded photon is unchanged. -/
private theorem source_rename (f : Fin n ↪ Fin m) (v : List (Point n))
    (s : Fin (lineCount v) → ℝ) (i : Fin n) :
    source (v.map (Point.rename f)) (s ∘ (lineEquiv f v).symm) (f i) = source v s i := by
  simp only [source, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  symm
  refine Fintype.sum_equiv (lineEquiv f v) _ _ (fun e => ?_)
  simp [lineVector_rename]

/-- The source is zero on complementary coordinates. -/
private theorem source_rename_outside (f : Fin n ↪ Fin m) (v : List (Point n))
    (s : Fin (lineCount v) → ℝ) {i : Fin m} (hi : i ∉ Set.range f) :
    source (v.map (Point.rename f)) (s ∘ (lineEquiv f v).symm) i = 0 := by
  simp [source, Finset.sum_apply, lineVector_rename_outside f v _ hi]

/-- The Schur term in the exponential is preserved. -/
private theorem exponent_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (t : Fin m → ℝ)
    (s : Fin (lineCount v) → ℝ) :
    exponent (v.map (Point.rename f)) t (s ∘ (lineEquiv f v).symm) = exponent v (fun i =>
        t (f i)) s := by
  unfold exponent
  rw [gramInv_rename f v t s _ _ (fun i => source_rename_outside f v s) (fun i =>
      source_rename_outside f v s)]
  congr 1 <;> exact funext (source_rename f v s)

/-- Covariances between gap rows are preserved. -/
private theorem gramInv_lineVector_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (t : Fin m → ℝ)
    (s : Fin (lineCount v) → ℝ) (e k : ℕ) :
    gramInv (v.map (Point.rename f)) t (s ∘ (lineEquiv f v).symm)
      (lineVector (v.map (Point.rename f)) e) (lineVector (v.map (Point.rename f)) k) =
      gramInv v (fun i => t (f i)) s (lineVector v e) (lineVector v k) := by
  rw [gramInv_rename f v t s _ _ (fun i => lineVector_rename_outside f v e) (fun i =>
      lineVector_rename_outside f v k)]
  rw [show lineVector (v.map (Point.rename f)) e ∘ f =
      lineVector v e from funext (lineVector_rename f v e),
    show lineVector (v.map (Point.rename f)) k ∘ f =
        lineVector v k from funext (lineVector_rename f v k)]

/-- The scalar numerator of an unpaired gap is preserved. -/
private theorem mean_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (t : Fin m → ℝ)
    (s : Fin (lineCount v) → ℝ) (e : Fin (lineCount v)) :
    lineMean (v.map (Point.rename f)) t (s ∘ (lineEquiv f v).symm) (lineEquiv f v e) =
      lineMean v (fun i => t (f i)) s e := by
  simp only [lineMean, lineEquiv_val]
  rw [gramInv_rename f v t s _ _
    (fun i => lineVector_rename_outside f v e) (fun i => source_rename_outside f v s)]
  rw [show lineVector (v.map (Point.rename f)) e ∘ f =
      lineVector v e from funext (lineVector_rename f v e),
    show source (v.map (Point.rename f)) (s ∘ (lineEquiv f v).symm) ∘ f = source v s from
      funext (source_rename f v s)]

/-- The entire Gaussian weight is invariant at corresponding lengths. -/
private theorem weight_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (d : ℝ)
    (t : Fin m → ℝ) (z : ℝ) (s : Fin (lineCount v) → ℝ) :
    gaussianWeight (v.map (Point.rename f)) d t z (s ∘ (lineEquiv f v).symm) =
      gaussianWeight v d (fun i => t (f i)) z s := by
  have hs : (∑ e, (s ∘ (lineEquiv f v).symm) e) = ∑ e, s e :=
    (lineEquiv f v).symm.sum_comp s
  rw [gaussianWeight, gaussianWeight, det_gram_rename, hs, exponent_rename]

/-- Keep the outer indices, embed the photon indices, and shift the gap indices. -/
private def traceIndex (f : Fin n ↪ Fin m) (q : ℕ) : ℕ :=
  if hlo : q < 2 then q
  else if h : q < 2 + n then 2 + (f ⟨q - 2, by omega⟩).val
  else 2 + m + (q - (2 + n))

/-- The three ranges of the trace index map are disjoint and injective on each range. -/
private theorem traceIndex_injective (f : Fin n ↪ Fin m) : Function.Injective (traceIndex f) := by
  intro q r h
  simp only [traceIndex] at h
  split_ifs at h <;> try omega
  have heq : f ⟨q - 2, by omega⟩ = f ⟨r - 2, by omega⟩ := Fin.ext (by omega)
  have hv : q - 2 = r - 2 := congrArg Fin.val (f.injective heq)
  omega

/-- An outer index keeps its name. -/
private theorem traceIndex_outer (f : Fin n ↪ Fin m) {q : ℕ} (hq : q < 2) :
    traceIndex f q = q := by
  simp [traceIndex, hq]

/-- A photon index moves with its photon. -/
private theorem traceIndex_photon (f : Fin n ↪ Fin m) (i : Fin n) :
    traceIndex f (2 + i.val) = 2 + (f i).val := by
  have hi : 2 + i.val < 2 + n := by omega
  have hlo : ¬2 + i.val < 2 := by omega
  simp [traceIndex, hi, hlo]

/-- A contracted gap index moves to the new gap range. -/
private theorem traceIndex_gap (f : Fin n ↪ Fin m) (k : ℕ) :
    traceIndex f (2 + n + k) = 2 + m + k := by
  have hlo : ¬2 + n + k < 2 := by omega
  have hhi : ¬2 + n + k < 2 + n := by omega
  simp [traceIndex, hlo, hhi]

/-- Membership of an outer index gives a positive count in the frame. -/
private theorem outer_index_lt {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : ∀ q, countF q (F ++ [.site pr, .site ki]) ≠ 0 → q < 2) {q : ℕ}
    (hq : Factor.site (.idx q) ∈ F ++ [.site pr, .site ki]) : q < 2 := by
  apply hF q
  apply Nat.ne_of_gt
  unfold countF
  exact List.countP_pos_iff.mpr ⟨.site (.idx q), hq, by simp⟩

/-- The index map fixes every factor in the frame or the two outer sites. -/
private theorem outer_factor_rename (f : Fin n ↪ Fin m)
    {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : ∀ q, countF q (F ++ [.site pr, .site ki]) ≠ 0 → q < 2)
    {a : Factor ℝ} (ha : a ∈ F ++ [.site pr, .site ki]) :
    a.sub (rename (traceIndex f)) = a := by
  rcases a with (a | q) | a
  · rfl
  · simp [Factor.sub, Letter.sub, rename, traceIndex_outer f (outer_index_lt hF ha)]
  · rfl

/-- The outer factor list is fixed by the index map. -/
private theorem frame_rename (f : Fin n ↪ Fin m)
    {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : ∀ q, countF q (F ++ [.site pr, .site ki]) ≠ 0 → q < 2) :
    F.map (Factor.sub (rename (traceIndex f))) = F := by
  calc
    _ = F.map id := List.map_congr_left fun a ha =>
      outer_factor_rename f hF (List.mem_append_left _ ha)
    _ = F := List.map_id F

/-- Every renamed point contributes the site obtained by renaming its index. -/
private theorem site_rename (f : Fin n ↪ Fin m)
    {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : ∀ q, countF q (F ++ [.site pr, .site ki]) ≠ 0 → q < 2) (p : Point n) :
    pointFactors pr ki (Point.rename f p) =
        (pointFactors pr ki p).map (Factor.sub (rename (traceIndex f))) := by
  cases p with
  | photon i => simp [Point.rename, pointFactors, Factor.sub, Letter.sub, rename, traceIndex_photon]
  | external =>
    have hpt := outer_factor_rename f hF (a := Factor.site pr) (by simp)
    simp [Point.rename, pointFactors, hpt]
  | unit => rfl
  | transfer =>
    have hk := outer_factor_rename f hF (a := Factor.site ki) (by simp)
    simp [Point.rename, pointFactors, hk]

/-- Transporting a permutation carries each gap to the corresponding partner. -/
@[simp] private theorem lineEquiv_permCongr_apply (f : Fin n ↪ Fin m) (v : List (Point n))
    (σ : Equiv.Perm (Fin (lineCount v))) (e : Fin (lineCount v)) :
    (lineEquiv f v).permCongr σ (lineEquiv f v e) = lineEquiv f v (σ e) := by
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Gap numerators carry either the same scalar or the shifted pair index. -/
private theorem numer_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (t : Fin m → ℝ)
    (z : ℝ) (s : Fin (lineCount v) → ℝ) (σ : Equiv.Perm (Fin (lineCount v))) (e :
        Fin (lineCount v)) :
    lineNumerator (v.map (Point.rename f)) t z (s ∘ (lineEquiv f v).symm)
      ((lineEquiv f v).permCongr σ) (lineEquiv f v e) =
      (lineNumerator v (fun i => t (f i)) z s σ e).sub (rename (traceIndex f)) := by
  simp only [lineNumerator, lineEquiv_permCongr_apply, (lineEquiv f v).injective.eq_iff]
  split
  · simp [mean_rename, Factor.sub]
  · simp [Fin.val_min, Factor.sub, Letter.sub, rename, traceIndex_gap]

/-- The word of matrices is relabeled entry by entry. -/
private theorem string_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (t : Fin m → ℝ)
    (z : ℝ) (s : Fin (lineCount v) → ℝ) (σ : Equiv.Perm (Fin (lineCount v)))
    {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : ∀ q, countF q (F ++ [.site pr, .site ki]) ≠ 0 → q < 2) :
    wordFactors (v.map (Point.rename f)) pr ki t z (s ∘ (lineEquiv f v).symm)
      ((lineEquiv f v).permCongr σ) =
      (wordFactors v pr ki (fun i => t (f i)) z s σ).map (Factor.sub (rename (traceIndex f))) := by
  simp only [wordFactors, List.map_flatten, List.map_reverse, List.map_ofFn]
  apply congrArg (fun l : List (List (Factor ℝ)) => l.reverse.flatten)
  apply List.ext_getElem (by simp)
  intro k _ _
  simp only [List.getElem_ofFn, Function.comp_apply, List.get_eq_getElem, List.getElem_map,
    List.map_append, site_rename f hF]
  by_cases hk : k < lineCount v
  · have hnew : k < lineCount (v.map (Point.rename f)) := (lineCount_rename f v) ▸ hk
    simp only [dite_eq_left hk, dite_eq_left hnew, List.map_cons, List.map_nil]
    exact congrArg (fun a => a :: _) (numer_rename f v t z s σ ⟨k, hk⟩)
  · have hnew : ¬k < lineCount (v.map (Point.rename f)) := (lineCount_rename f v) ▸ hk
    simp only [dite_eq_right hk, dite_eq_right hnew, List.map_nil]

/-- The gap equivalence sends involutions to involutions in both directions. -/
private theorem pairings_rename (f : Fin n ↪ Fin m) (v : List (Point n))
    (σ : Equiv.Perm (Fin (lineCount v))) :
    σ ∈ pairings (lineCount v) ↔
        (lineEquiv f v).permCongr σ ∈ pairings (lineCount (v.map (Point.rename f))) := by
  simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h e
    obtain ⟨e, rfl⟩ := (lineEquiv f v).surjective e
    simpa only [lineEquiv_permCongr_apply] using congrArg (lineEquiv f v) (h e)
  · intro h e
    apply (lineEquiv f v).injective
    simpa only [lineEquiv_permCongr_apply] using h (lineEquiv f v e)

/-- Each pairing has the same coefficient and trace at the corresponding lengths. -/
private theorem moment_rename (f : Fin n ↪ Fin m) (v : List (Point n)) (d : ℝ)
    (t : Fin m → ℝ) (z : ℝ) (s : Fin (lineCount v) → ℝ)
    {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : ∀ q, countF q (F ++ [.site pr, .site ki]) ≠ 0 → q < 2) :
    traceMoment (v.map (Point.rename f)) d F pr ki t z (s ∘ (lineEquiv f v).symm) =
      traceMoment v d F pr ki (fun i => t (f i)) z s := by
  symm
  unfold traceMoment
  refine Finset.sum_equiv (lineEquiv f v).permCongr (pairings_rename f v) (fun σ _ => ?_)
  congr 1
  · refine Fintype.prod_equiv (lineEquiv f v) _ _ (fun e => ?_)
    simp only [lineEquiv_permCongr_apply, Fin.lt_def, lineEquiv_val, gramInv_lineVector_rename]
  · have h := wordTrace_rename d 1 (fun x y : ℝ => -(x * y)) (traceIndex_injective f)
      (F ++ wordFactors v pr ki (fun i => t (f i)) z s σ)
    rw [List.map_append, frame_rename f hF, ← string_rename f v t z s σ hF] at h
    exact h.symm

/-- Casting the common number of gaps identifies the signed integrals. -/
private theorem integral_lineCount_congr {N M : ℕ} (h : N = M)
    (g : (Fin N → ℝ) → ℝ) (g' : (Fin M → ℝ) → ℝ)
    (hg : ∀ s, g' (s ∘ (finCongr h).symm) = g s) :
    (-1 : ℝ) ^ M * (∫ s in orth (Fin M), g' s) =
      (-1 : ℝ) ^ N * (∫ s in orth (Fin N), g s) := by
  subst M
  have heq : g' = g := funext (fun s => hg s)
  rw [heq]

/-- **The names of the photons do not matter**, if the outer factor and the letters of the external
vertex and of the transfer point use only the names `0` and `1`. -/
theorem wordIntegral_rename (f : Fin n ↪ Fin m) (v : List (Point n)) {F : List (Factor ℝ)}
    {pr ki : Letter ℝ} (hF : ∀ q, countF q (F ++ [.site pr, .site ki]) ≠ 0 → q < 2) (d : ℝ)
    (t : Fin m → ℝ) (z : ℝ) :
    wordIntegral (v.map (Point.rename f)) d t z F pr ki = wordIntegral v d (fun i =>
        t (f i)) z F pr ki := by
  unfold wordIntegral
  refine integral_lineCount_congr (lineCount_rename f v) _ _ (fun s => ?_)
  change gaussianWeight (v.map (Point.rename f)) d t z (s ∘ (lineEquiv f v).symm) *
      traceMoment (v.map (Point.rename f)) d F pr ki t z (s ∘ (lineEquiv f v).symm) = _
  rw [weight_rename, moment_rename f v d t z s hF]

end

end QED.FourLoop.GroupV.Word

end
