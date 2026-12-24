/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtFacSwap
public import QED.ThreeLoopE.SetECtDens
import QED.ChainProof.SetEThreeIns
import QED.ChainProof.SetECtProjTwoPv

/-!
# The Gaussian integral of the labels of a counterterm factor

The factors of `ctDens` have their own lines `(L, e)`. `CtLines f L e π act` says that the lines
`act` are the lines `π i` of the three-loop family `f`, up to the sign of the loop momenta, and that
the other lines vanish. Then insertions on these lines are insertions on the lines of `f`
(`CtLines.gInsPow_eq`), the numerator `ctPoly` of a combination of labels, lifted to common powers,
has the Gaussian integral `π⁶ gGauss · ctNum` (`CtLines.integral_ctPoly`), and over the denominators
of `f` it is the combination of labels (`eval_ctPoly`).
-/

@[expose] public section

open Complex MeasureTheory
open QED.Algebra.IBPCert QED.ThreeLoopE
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetECtProj

namespace QED.ChainProof.SetEThree

/-- **The lines of a factor in a three-loop family.** -/
structure CtLines (f : Fin 10) (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (π : Equiv.Perm (Fin 9))
    (act : Finset (Fin 9)) : Prop where
  sq : ∀ i ∈ act, ∀ a b, lineCo f (π i) a * lineCo f (π i) b = L i a * L i b
  ext : ∀ i ∈ act, ∀ a, extCo f (π i) * lineCo f (π i) a = -(e i * L i a)
  zero : ∀ i ∉ act, L i = 0

/-- The parameters of the lines of the family. -/
def ctRe (π : Equiv.Perm (Fin 9)) (act : Finset (Fin 9)) (β : Fin 9 → ℝ) (j : Fin 9) : ℝ :=
  if π.symm j ∈ act then β (π.symm j) else 0

/-- The numerator of the labels `T`, lifted to the powers `ν`, in the denominators of the family. -/
noncomputable def ctPoly (π : Equiv.Perm (Fin 9)) (ν : List ℤ) (T : LinComb) :
    MvPolynomial (Fin 9) ℂ :=
  (T.map fun t => MvPolynomial.C (Poly.eval 4 t.2 * (sgT t.1 : ℂ)) *
    ∏ i, MvPolynomial.X (π i) ^ gPow ν t.1 i).sum

/-- A label has powers at most `ν`, and none on the lines outside `act`; its sign is `sgT`. -/
def ctOk (act : Finset (Fin 9)) (ν : List ℤ) (t : List ℤ × Poly) : Bool :=
  decide (∀ i : Fin 9, t.1.getD i.val 0 ≤ ν.getD i.val 0) &&
    decide (∀ i : Fin 9, i ∉ act → gPow ν t.1 i = 0) &&
      decide (∏ i : Fin 9, (-1 : ℤ) ^ (t.1.getD i.val 0).natAbs = sgT t.1)

namespace CtLines

variable {f : Fin 10} {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {π : Equiv.Perm (Fin 9)}
  {act : Finset (Fin 9)}

private theorem sum_re (β : Fin 9 → ℝ) {F G : Fin 9 → ℝ} (h : ∀ i ∈ act, F (π i) = G i)
    (h0 : ∀ i ∉ act, G i = 0) : ∑ j, ctRe π act β j * F j = ∑ i, β i * G i := by
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ act
  · simp [ctRe, hi, h i hi]
  · simp [ctRe, hi, h0 i hi]

theorem gMat_eq (H : CtLines f L e π act) (β : Fin 9 → ℝ) :
    gMat (lineCo f) (ctRe π act β) = gMat L β := by
  ext a b
  simp only [gMat, Matrix.of_apply]
  exact sum_re β (fun i hi => by exact_mod_cast H.sq i hi a b) fun i hi => by simp [H.zero i hi]

theorem gGauss_eq (H : CtLines f L e π act) (d : ℂ) (β : Fin 9 → ℝ) :
    gGauss L e d β = gGauss (lineCo f) (extCo f) d (ctRe π act β) := by
  have h : gVec (lineCo f) (extCo f) (ctRe π act β) = -gVec L e β := by
    ext a
    simp only [gVec, Pi.neg_apply, ← Finset.sum_neg_distrib, ← mul_neg]
    exact sum_re β (fun i hi => by
      have h := congrArg ((↑) : ℤ → ℝ) (H.ext i hi a)
      push_cast at h
      linarith) fun i hi => by simp [H.zero i hi]
  simp only [gGauss, gU, gF, H.gMat_eq, h, Matrix.mulVec_neg, neg_dotProduct_neg]

private theorem re_update {i : Fin 9} (hi : i ∈ act) (β : Fin 9 → ℝ) (t : ℝ) :
    ctRe π act (Function.update β i t) = Function.update (ctRe π act β) (π i) t := by
  funext j
  obtain ⟨i', rfl⟩ := π.surjective j
  by_cases h : i' = i
  · subst h; simp [ctRe, hi]
  · simp [ctRe, h]

private theorem ins_re {i : Fin 9} (hi : i ∈ act) (n : ℕ) (g : (Fin 9 → ℝ) → ℂ) :
    (gIns i)^[n] (fun β => g (ctRe π act β)) = fun β => (gIns (π i))^[n] g (ctRe π act β) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext β
    have h : ctRe π act β (π i) = β i := by simp [ctRe, hi]
    simp only [gIns, re_update hi, h]

/-- **Insertions on the lines of the factor are insertions on those of the family.** -/
theorem gInsPow_eq (H : CtLines f L e π act) {k : Fin 9 → ℕ} (hk : ∀ i ∉ act, k i = 0)
    {β : Fin 9 → ℝ} (hβ : ctRe π act β ∈ gaussDom) : gInsPow k (gGauss L e 4) β =
      gInsPow (fun j => k (π.symm j)) (gGauss (lineCo f) (extCo f) 4) (ctRe π act β) := by
  have h1 : ∀ l : List (Fin 9), l.foldr (fun i g => (gIns i)^[k i] g) (gGauss L e 4) =
      fun β => (l.map π).foldr (fun j g => (gIns j)^[k (π.symm j)] g)
        (gGauss (lineCo f) (extCo f) 4) (ctRe π act β) := fun l => by
    induction l with
    | nil => exact funext fun β => H.gGauss_eq 4 β
    | cons i l ih =>
      rw [List.foldr_cons, ih, List.map_cons, List.foldr_cons, Equiv.symm_apply_apply]
      by_cases hi : i ∈ act
      · exact ins_re hi _ _
      · rw [hk i hi]; rfl
  rw [gInsPow, h1]
  refine foldr_gIns_eq_gInsPow f _ ?_ hβ
  exact (List.perm_ext_iff_of_nodup ((List.nodup_finRange 9).map π.injective)
    (List.nodup_finRange 9)).2 fun j => by simpa using ⟨π.symm j, by simp⟩

/-- **The Gaussian integral of the numerator.** -/
theorem integral_ctPoly (H : CtLines f L e π act) {ν : List ℤ} {T : LinComb}
    (hT : T.all (ctOk act ν) = true) {β : Fin 9 → ℝ} (hβ : ctRe π act β ∈ gaussDom) :
    ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) (ctPoly π ν T) *
        exp (-∑ i, (ctRe π act β i : ℂ) * wickDen f ℓ i) =
      (Real.pi : ℂ) ^ 6 * (gGauss L e 4 β * MvPolynomial.aeval (gPt L e 4 β) (ctNum L e ν T)) := by
  have hU : 0 < gU L β := by
    rw [gU, ← H.gMat_eq β]
    exact (posDef_gMat f hβ).det_pos
  have hterm : ∀ (ℓ : Fin 3 → Fin 4 → ℝ) (t : List ℤ × Poly),
      MvPolynomial.eval (wickDen f ℓ) (MvPolynomial.C (Poly.eval 4 t.2 * (sgT t.1 : ℂ)) *
        ∏ i, MvPolynomial.X (π i) ^ gPow ν t.1 i) = Poly.eval 4 t.2 * (sgT t.1 : ℂ) *
          ∏ j, wickDen f ℓ j ^ gPow ν t.1 (π.symm j) := fun ℓ t => by
    rw [← Equiv.prod_comp π fun j => wickDen f ℓ j ^ gPow ν t.1 (π.symm j)]
    simp
  have h : Integrable (fun ℓ => MvPolynomial.eval (wickDen f ℓ) (ctPoly π ν T) *
      exp (-∑ i, (ctRe π act β i : ℂ) * wickDen f ℓ i)) ∧
      ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) (ctPoly π ν T) *
        exp (-∑ i, (ctRe π act β i : ℂ) * wickDen f ℓ i) = (Real.pi : ℂ) ^ 6 *
          (T.map fun t => Poly.eval 4 t.2 * (sgT t.1 : ℂ) *
            gInsPow (gPow ν t.1) (gGauss L e 4) β).sum := by
    induction T with
    | nil => simp [ctPoly]
    | cons t T ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hT
      obtain ⟨h1, h2⟩ := ih hT.2
      have hk : ∀ i ∉ act, gPow ν t.1 i = 0 := by
        have := hT.1
        simp only [ctOk, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.2
      have h3 := (integrable_insertions f (fun j => gPow ν t.1 (π.symm j)) hβ).const_mul
        (Poly.eval 4 t.2 * (sgT t.1 : ℂ))
      have e1 : ∀ ℓ, MvPolynomial.eval (wickDen f ℓ) (ctPoly π ν (t :: T)) *
          exp (-∑ i, (ctRe π act β i : ℂ) * wickDen f ℓ i) =
            Poly.eval 4 t.2 * (sgT t.1 : ℂ) * ((∏ j, wickDen f ℓ j ^ gPow ν t.1 (π.symm j)) *
              exp (-∑ i, (ctRe π act β i : ℂ) * wickDen f ℓ i)) +
                MvPolynomial.eval (wickDen f ℓ) (ctPoly π ν T) *
                  exp (-∑ i, (ctRe π act β i : ℂ) * wickDen f ℓ i) := fun ℓ => by
        rw [ctPoly, List.map_cons, List.sum_cons, map_add, hterm, ctPoly]
        ring
      simp only [e1]
      refine ⟨h3.add h1, ?_⟩
      rw [integral_add h3 h1, h2, integral_const_mul, ← gInsPow_gaussMom_eq_integral f _ hβ,
        gInsPow_gaussMom f _ hβ, ← H.gInsPow_eq hk hβ, List.map_cons, List.sum_cons]
      ring
  rw [h.2, ctNum, ← gLift_eq 4 hU sgT (gPow ν) T]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  have := gGauss_ne_zero (L := L) (e := e) 4 hU
  field_simp

end CtLines

/-- **The labels over the common denominator.** -/
theorem eval_ctPoly {act : Finset (Fin 9)} (π : Equiv.Perm (Fin 9)) {ν : List ℤ}
    (hν : ∀ i : Fin 9, 0 ≤ ν.getD i.val 0) {T : LinComb} (hT : T.all (ctOk act ν) = true)
    {D : Fin 9 → ℂ} (hD : ∀ i, D i ≠ 0) :
    LinComb.eval (seTraceEvalKiraLabel fun i => D (π i)) 4 T *
        ∏ i, D (π i) ^ (ν.getD i.val 0).toNat = MvPolynomial.eval D (ctPoly π ν T) := by
  induction T with
  | nil => simp [ctPoly]
  | cons t T ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hT
    have ht := hT.1
    simp only [ctOk, Bool.and_eq_true, decide_eq_true_eq] at ht
    have h1 : seTraceEvalKiraLabel (fun i => D (π i)) t.1 *
        ∏ i, D (π i) ^ (ν.getD i.val 0).toNat = (sgT t.1 : ℂ) * ∏ i, D (π i) ^ gPow ν t.1 i := by
      rw [← ht.2, Int.cast_prod, ← Finset.prod_mul_distrib]
      change (∏ i : Fin 9, (-D (π i)) ^ (-(t.1.getD i.val 0))) * _ = _
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h2 := ht.1.1 i
      have h3 := kira_factor (hD (π i)) (l := t.1.getD i.val 0) (n := (ν.getD i.val 0).toNat)
        (by rw [Int.toNat_of_nonneg (hν i)]; exact h2)
      rw [h3, gPow, Int.toNat_of_nonneg (hν i)]
      push_cast
      rfl
    rw [LinComb.eval_cons, add_mul, ih hT.2, mul_assoc, h1,
      show ctPoly π ν (t :: T) = _ + ctPoly π ν T from List.sum_cons, map_add]
    simp only [map_mul, map_prod, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    ring

end QED.ChainProof.SetEThree

end
