/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LongFun
public import QED.Algebra.RatCert.Stored

/-!
# Relations with long coefficients: the meaning

`LongLaneSound` says that an accepted relation holds in each lane, up to a power of `d - 4` if only
the first powers are compared. `LongValueSound` says that the sum over the terms is the value of the
record. `longRelation_tableValue_of` puts them together for values in the table of a sector.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay
noncomputable section

open QED.Algebra.RowCert (Pol2 co ev)

/-- The terms as a list. -/
def LongTerms.list : LongTerms → List (ℕ × Cofactor × Label)
  | .z => []
  | .c p f L l => (p, f, L) :: l.list

/-- All terms of a long relation. -/
def LongRelation.list (r : LongRelation) : List (ℕ × Cofactor × Label) := r.p.list ++ r.n.list

/-- The function `p` of a record at a point. -/
def StoredValue.fn (Fs : ℕ → Factor) (x y : ℂ) (V : StoredValue) (p : ℕ) : ℂ :=
  ev x y (V.num p) / denominator Fs x y (functionInteger V.x p) (columnAndPowers V.x p / 2 ^ 64)

/-- The sum of the terms, where the label `L` has the value `X L`. -/
def LongRelation.val (Fs : ℕ → Factor) (x y : ℂ) (r : LongRelation) (X : Label → ℂ) : ℂ :=
    (r.list.map fun u => r.V.fn Fs x y u.1 * X u.2.2).sum

/-- **An accepted long relation holds in each lane**, up to the power `comparedPowers q t` of `e` if
`q` is not zero. -/
def LongLaneSound : Prop := ∀ (Fs : ℕ → Factor) (P : PackParams) (c : DigitClass) (q g : ℕ)
    (r : LongRelation), checkParams P = true → checkLongShape r = true →
  checkLongInGroup Fs P c q g r = true → (∀ u ∈ r.list, smallLabelInGroup P g u.2.2 = true) →
      smallLabelInGroup P g r.M = true →
  ∀ t < P.ts, ∃ R : Pol2, (q = 0 → R = 0) ∧ ∀ x y : ℂ, (∀ i < 64, ev x y (Fs i).pol ≠ 0) →
    r.val Fs x y (fun L => ev x y (labelPoly P L g t)) =
      (denominator Fs x y (cofactorInteger r.v) (cofactorPowers r.v) * ev x y (labelPoly P r.M g t)
          + y ^ comparedPowers q t * ev x y R) / denominator Fs x y r.K r.E

/-- **The comparison with a mask**: the difference has small coefficients in each lane, so the
places are independent. -/
def CompareSound : Prop := ∀ (P : PackParams) (q a b B : ℕ) (D : ℕ → Pol2), 1 ≤ P.w →
    B < 2 ^ (P.w - 1) → (∀ t, Bd (D t) B P.nz P.nh) →
  (a : ℤ) - b = ∑ t ∈ Finset.range P.ts, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (D t) * 2 ^
      (P.w * P.nz * P.nh * t) →
  compareLanes P q a b = true → ∀ t < P.ts, (q = 0 → D t = 0) ∧ ∀ i j, j < comparedPowers q t →
      co (D t) i j = 0

/-- The same from the parts. -/
def LongFromParts : Prop := BlockSound → CofactorSound → CompareSound → LongLaneSound

/-- **The sum over the terms is the value of the record**, if the columns have the values of the
labels. -/
def LongValueSound : Prop := ∀ (Fs : ℕ → Factor) (r : LongRelation), checkLongShape r = true →
    ∀ (J : ℕ → ℂ) (x y : ℂ) (X : Label → ℂ),
  (∀ u ∈ r.list, J u.2.2.key = X u.2.2) → r.V.val Fs J x y = r.val Fs x y X

/-- The labels of a relation with the numbers of the functions. -/
def LongRelation.labs (r : LongRelation) : List (ℕ × Label) := r.list.map fun u => (u.1, u.2.2)

/-- The sum of the terms depends only on the record and on the labels with their numbers. -/
theorem LongRelation.val_labs (Fs : ℕ → Factor) (x y : ℂ) (r : LongRelation) (X : Label → ℂ) :
    r.val Fs x y X = (r.labs.map fun u => r.V.fn Fs x y u.1 * X u.2).sum := by
  rw [LongRelation.val, LongRelation.labs, List.map_map]
  rfl

/-- **An accepted exact relation between values of the table.** The constants of the cofactors
depend on the class of the group, so there is one form `rs g` of the relation for each group; the
record, the labels and the powers are the same. -/
theorem longRelation_tableValue_of (h1 : LongLaneSound) (h2 : LongValueSound) {Fs : ℕ → Factor}
    {P : ℕ → PackParams} {cs : ℕ → DigitClass} {G : ℕ} {rs : ℕ → LongRelation} {r : LongRelation}
    (hr : ∀ g < G, (rs g).V = r.V ∧ (rs g).K = r.K ∧ (rs g).E = r.E ∧ (rs g).M = r.M ∧
        (rs g).labs = r.labs ∧
      cofactorInteger (rs g).v = cofactorInteger r.v ∧ cofactorPowers (rs g).v = cofactorPowers r.v)
    (hP : ∀ g < G, checkParams (P g) = true) (h0 : checkLongShape r = true) (hA : ∀ g < G,
        checkLongShape (rs g) = true)
    (hR : ∀ g < G, checkLongInGroup Fs (P g) (cs g) 0 g (rs g) = true)
    (hL : ∀ g < G, ∀ u ∈ r.labs, smallLabelInGroup (P g) g u.2 = true) (hM : ∀ g < G,
        smallLabelInGroup (P g) g r.M = true)
    (I : ℕ → ℕ → ℂ) (J : ℕ → ℂ) (x y : ℂ) (hF : ∀ i < 64, ev x y (Fs i).pol ≠ 0)
    (hJ : ∀ u ∈ r.labs, J u.2.key = tableValue P G I x y u.2) :
    r.V.val Fs J x y = denominator Fs x y (cofactorInteger r.v) (cofactorPowers r.v) / denominator
        Fs x y r.K r.E * tableValue P G I x y r.M := by
  rw [h2 Fs r h0 J x y (tableValue P G I x y) fun u hu => hJ (u.1, u.2.2) (List.mem_map_of_mem hu),
      LongRelation.val_labs]
  have h3 : ∀ l : List (ℕ × Label), (l.map fun u => r.V.fn Fs x y u.1 * tableValue P G I x y
      u.2).sum =
      ∑ g ∈ Finset.range G, ∑ t ∈ Finset.range (P g).ts,
        (l.map fun u => r.V.fn Fs x y u.1 * ev x y (labelPoly (P g) u.2 g t)).sum * I g t := by
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      congr 1
      simp only [tableValue, Finset.mul_sum, mul_assoc]
  rw [h3, tableValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hg := Finset.mem_range.1 hg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hr g hg
  obtain ⟨R, h4, h5⟩ := h1 Fs (P g) (cs g) 0 g (rs g) (hP g hg) (hA g hg) (hR g hg)
    (fun u hu => hL g hg (u.1, u.2.2) (a5 ▸ List.mem_map_of_mem hu)) (a4 ▸ hM g hg) t
        (Finset.mem_range.1 ht)
  have h6 := h5 x y hF
  rw [LongRelation.val_labs, a1, a2, a3, a4, a5, a6, a7] at h6
  rw [h6, h4 rfl]
  simp only [map_zero, mul_zero, add_zero]
  ring

end
end QED.Algebra.RatCert.Replay

end
