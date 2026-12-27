/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracSub
public import QED.FourLoop.LoopB.LinkWordQ

/-!
# Group IV(b): the places of the inner photon

For one arrangement and one word of the electron line, the sum over the places of the values minus
the values of the subtracted products: the terms `slash l` of the self-energies cancel against the
vertices, and mass insertions in the propagators with the momentum `l` remain.

* `massOne a b c …`: the ten loops with the lines `a`, `b`, `c`, the insertions `x` before `y`, and
  a mass insertion on the line `a`;
* `delta E w x y v f s`: the difference at one place;
* `pair_sum`: the sum over the places for one order of the insertions.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.TwoLoopSESector

namespace QED.FourLoop.LoopB.Link

open QED.DimReg.Frac (wordQ denom lineV Free Off)

/-! ### The letters -/

/-- What is needed of the five letters of a loop: each index occurs twice, the index of the inner
photon does not occur, and the momenta do not contain `k₂` and `k₃`. -/
structure Letters (o₀ o₁ o₂ x y : FormalTrace.Letter Mom) : Prop where
  pair : PairedF [.site o₀, .site o₁, .site o₂, .site x, .site y]
  free : countF 3 [.site o₀, .site o₁, .site o₂, .site x, .site y] = 0
  off : ∀ v, .vec v ∈ [o₀, o₁, o₂, x, y] → v 2 = 0 ∧ v 3 = 0

theorem countF_cons_site (q : ℕ) (z : FormalTrace.Letter Mom) (s : List (Factor Mom)) :
    countF q (.site z :: s) = countF q [.site z] + countF q s := countF_append q [.site z] s

theorem Letters.swap {o₀ o₁ o₂ x y : FormalTrace.Letter Mom} (h : Letters o₀ o₁ o₂ x y) :
    Letters o₀ o₁ o₂ y x := by
  have hp : List.Perm [o₀, o₁, o₂, x, y] [o₀, o₁, o₂, y, x] :=
    .cons _ (.cons _ (.cons _ (.swap _ _ _)))
  have hp' : List.Perm [Factor.site o₀, .site o₁, .site o₂, .site x, .site y]
      [.site o₀, .site o₁, .site o₂, .site y, .site x] := hp.map Factor.site
  refine ⟨h.pair.perm hp', ?_, fun v hv => h.off v (hp.symm.subset hv)⟩
  rw [countF, ← hp'.countP_eq]
  exact h.free

/-- The letters of a word of the electron line. -/
theorem letters_word (E : Fin 3) (w : Fin 27) : Letters (outerLetter E w 0) (outerLetter E w 1)
    (outerLetter E w 2) (wordLetter E w 3) (wordLetter E w 4) := by
  have h1 : ∀ E w, countF 3 [.site (outerLetter E w 0), .site (outerLetter E w 1),
      .site (outerLetter E w 2), .site (wordLetter E w 3), .site (wordLetter E w 4)] = 0 := by
    decide
  have h2 : ∀ E w, ∀ z ∈ [outerLetter E w 0, outerLetter E w 1, outerLetter E w 2,
      wordLetter E w 3, wordLetter E w 4], (match z with
        | .vec v => decide (v 2 = 0 ∧ v 3 = 0) | .idx q => decide (q = 1 ∨ q = 2)) = true := by
    decide
  have h3 : ∀ E w, ∀ q ∈ [1, 2], (countF q [.site (outerLetter E w 0), .site (outerLetter E w 1),
      .site (outerLetter E w 2), .site (wordLetter E w 3), .site (wordLetter E w 4)] = 0 ∨
        countF q [.site (outerLetter E w 0), .site (outerLetter E w 1),
          .site (outerLetter E w 2), .site (wordLetter E w 3), .site (wordLetter E w 4)] = 2) := by
    decide
  refine ⟨fun q => ?_, h1 E w, fun v hv => by simpa using h2 E w _ hv⟩
  by_cases hq : q = 1 ∨ q = 2
  · exact h3 E w q (by simpa using hq)
  · left
    rw [countF, List.countP_eq_zero]
    intro f hf
    have hf' : f ∈ [outerLetter E w 0, outerLetter E w 1, outerLetter E w 2, wordLetter E w 3,
      wordLetter E w 4].map Factor.site := hf
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hf'
    have h4 := h2 E w z hz
    rcases z with v | r
    · simp
    · simp only [decide_eq_true_eq] at h4 ⊢
      rintro rfl
      exact hq h4

/-! ### The words -/

section Words

variable (a b c : Mom) (o₀ o₁ o₂ x y : FormalTrace.Letter Mom)

/-- The ten loops with a mass insertion on the line `a`. -/
def massOne : List (List (Factor Mom)) := [
  [.prop a, .prop a, .site x, .prop a, .site y, .prop a, .site o₀, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .prop a, .site y, .prop a, .site o₀, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site y, .prop a, .prop a, .site o₀, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .prop a, .site x, .prop a, .site o₀, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .prop a, .site o₀, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .prop a, .site x, .prop a, .site o₀, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .prop a, .site o₀, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .prop a, .site o₀, .prop b, .site x, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .prop a, .site o₀, .prop b, .site x, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .prop a, .site o₀, .prop b, .site o₁, .prop c, .site x, .prop c, .site y, .prop c,
    .site o₂]]

end Words

/-! ### One place -/

section Place

variable (E : Fin 3) (w : Fin 27) (x y : FormalTrace.Letter Mom) (v : Bool) (f s : Fin 5)

/-- `Place.seg` for the insertions `x`, `y` on the lines `f`, `s`. -/
def segL (i n : Fin 5) : List (Factor Mom) :=
  segment (line E n) x y (decide (i = f)) (decide (i = s))

/-- `Place.inside` for these insertions. -/
def insideL : List (Factor Mom) :=
  if v then segL E x y f s 1 1 ++ .site (outerLetter E w 0) :: segL E x y f s 2 2 else
    segL E x y f s 1 1

/-- `Place.around` for these insertions. -/
def aroundL (t : List (Factor Mom)) : List (Factor Mom) :=
  segL E x y f s 0 0 ++ .site (.idx 3) :: t ++ .site (.idx 3) ::
    ((if v then [] else segL E x y f s 2 0 ++ [.site (outerLetter E w 0)]) ++
      segL E x y f s 3 3 ++ .site (outerLetter E w 1) :: segL E x y f s 4 4 ++
        [.site (outerLetter E w 2)])

/-- The value of a word with the inner photon. -/
noncomputable def photonVal (d M : ℝ) (t : List (Factor Mom)) : ℂ :=
  valueU d M (front E w M * (lineU M 3)⁻¹ * wordQ d M t)

/-- **The difference at one place.** -/
noncomputable def delta (d M : ℝ) : ℂ :=
  photonVal E w d M (aroundL E w x y v f s (insideL E w x y v f s)) -
    ((subInside inner (insideL E w x y v f s)).map fun t =>
      (t.1 : ℂ) * photonVal E w d M (aroundL E w x y v f s t.2)).sum

/-- The function of the vertex. -/
noncomputable def cB (d M : ℝ) : Frac.Fld 4 := Frac.coefB vecU (massU M) d M 12 3

/-- The function of the mass insertion that remains. -/
noncomputable def cM (d M : ℝ) : Frac.Fld 4 :=
  Frac.coefS vecU (massU M) d M 12 3 + algebraMap ℝ _ M * cB d M

/-- The value of a word with the function `cB`. -/
noncomputable def vertVal (d M : ℝ) (t : List (Factor Mom)) : ℂ :=
  valueU d M (front E w M * cB d M * wordQ d M t)

/-- The value of a word with the function `cM`. -/
noncomputable def massWordVal (d M : ℝ) (t : List (Factor Mom)) : ℂ :=
  valueU d M (front E w M * cM d M * wordQ d M t)

end Place

/-! ### The lines -/

theorem vecU_eq_zero {i : Fin 13} {a : Fin 5} (h : (secU.var i).u.getD a 0 = 0) :
    vecU i a = 0 := by rw [vecU, Var.vec, h, Int.cast_zero]

theorem tad (M : ℝ) : Frac.Tad vecU (massU M) 2 12 3 := by
  refine ⟨fun a ha => ?_, ?_, fun a ha => ?_, ?_, ?_⟩
  · exact vecU_eq_zero (by revert a; decide)
  · simp [vecU, Var.vec, secU, outerVars, Sec.var]
  · exact vecU_eq_zero (by revert a; decide)
  · simp [vecU, Var.vec, secU, outerVars, Sec.var]
  · simp [massU, secU, outerVars, Sec.var]

theorem only_inner : Frac.Only (L := 4) 2 inner := ⟨by decide, by decide⟩

theorem massU_twelve (M : ℝ) : massU M 12 = M ^ 2 := by
  simp [massU, secU, outerVars, Sec.var]

theorem off_free {j : Fin 4} {v : Mom} {i : Fin 13} {M : ℝ} (hv : lineV M v = lineU M i)
    (hi : (secU.var i).u.getD j.castSucc 0 = 0) :
    (lineV M v)⁻¹ ∈ Free vecU (massU M) j := by
  rw [hv]; exact Frac.inv_free (vecU_eq_zero hi)

/-- The coefficient of a word does not contain `k₂` and `k₃`. -/
theorem front_free (E : Fin 3) (w : Fin 27) (M : ℝ) {j : Fin 4} (hj : j = 2 ∨ j = 3) :
    front E w M ∈ Free vecU (massU M) j := by
  have h1 : (photonMom E).1 j.castSucc = 0 := by revert E j; decide
  have h2 : (photonMom E).2 j.castSucc = 0 := by revert E j; decide
  have h3 : ext j.castSucc = 0 := by rcases hj with rfl | rfl <;> decide
  refine Subalgebra.mul_mem _ ?_ ?_
  · have hdot : ∀ v w : Mom, v j.castSucc = 0 → w j.castSucc = 0 →
        dotOf (Frac.dot (L := 4)) v w ∈ Free vecU (massU M) j := fun v w hv hw =>
      Frac.dotV_free hv hw
    refine Subalgebra.list_sum_mem _ fun t ht => ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subalgebra.mul_mem _ (Frac.intCast_free _) (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hdot _ _ h1 h1) _)
        (Subalgebra.pow_mem _ (hdot _ _ h1 h2) _)) (Subalgebra.pow_mem _ (hdot _ _ h2 h2) _))
          (Subalgebra.pow_mem _ (hdot _ _ h1 h3) _)) (Subalgebra.pow_mem _ (hdot _ _ h2 h3) _))
  · have hi : ∀ i ∈ [0, 1, 2, 4, 5], (lineU M i)⁻¹ ∈ Free vecU (massU M) j := fun i hi =>
      Frac.inv_free (vecU_eq_zero (by clear h1 h2 h3; revert i j; decide))
    simp only [mul_inv]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (hi 0 (by simp)) (hi 1 (by simp))) (hi 2 (by simp))) (hi 4 (by simp))) (hi 5 (by simp))

end QED.FourLoop.LoopB.Link

end
