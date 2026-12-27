/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Target
public import QED.FourLoop.SetThree.Num.MassRho

/-!
# The density with a massive photon in the labels of a sector

`hasVal_massLabels`: the value of `hasVal_massRho` for a sector of a list of sectors. The sum over
the labels is written as a combination of products of linear forms, applied to the label of the
powers `ν` (`massTgt`). A denominator that is inserted `k` times gives `k` factors: the operator
which lowers its power, for the massive photon minus the squared mass. So this is the left side
which `checkT` reads.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert

namespace QED.DimReg.GaussForm

variable {L K N : ℕ} {E : GaussForm L K} {g : Fin N ↪ Fin K} {d s T : ℝ} {q : Fin K}

theorem polyVal_sum {ι : Type*} (S : Finset ι) (n : Fin K → ℤ) (r : ι → MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n (∑ i ∈ S, r i) = ∑ i ∈ S, E.polyVal g d s n (r i) := by
  simp only [polyVal_eq, map_sum]

/-- A product of powers of the operators. -/
theorem polyVal_prod_X (k : Fin K → ℕ) : ∀ n : Fin K → ℤ,
    E.polyVal g d s n (∏ b, MvPolynomial.X b ^ k b) = E.val g d s fun b => n b - k b := by
  induction k using jet_nat_induction with
  | h0 => intro n; simpa using GaussCert.polyVal_one E g d s n
  | h1 k a ih =>
    intro n
    have h1 : ∏ b : Fin K, (MvPolynomial.X b : MvPolynomial (Fin K) ℝ) ^
        (k + Pi.single a 1 : Fin K → ℕ) b = MvPolynomial.X a * ∏ b, MvPolynomial.X b ^ k b := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      rw [Finset.prod_eq_single a (fun b _ h => by simp [h]) (by simp)]
      simp
    rw [h1, GaussCert.polyVal_X_mul, ih]
    congr 1
    funext b
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h]

/-- **The value after the change of a mass**, by the operators which lower the powers. -/
theorem polyVal_shift (n : Fin K → ℤ) (k : Fin K → ℕ) :
    E.polyVal g d s (fun b => n b + k b)
      (∏ b, (MvPolynomial.X b + MvPolynomial.C (if b = q then -T else 0)) ^ k b) =
        E.shiftVal g d s T q n k := by
  classical
  have h1 : ∏ b, (MvPolynomial.X b + MvPolynomial.C (if b = q then -T else 0) :
      MvPolynomial (Fin K) ℝ) ^ k b = ∑ j ∈ Finset.range (k q + 1),
        MvPolynomial.C (((k q).choose j : ℝ) * (-T) ^ (k q - j)) *
          ∏ b, MvPolynomial.X b ^ Function.update k q j b := by
    have h2 (j : ℕ) : ∏ b, (MvPolynomial.X b : MvPolynomial (Fin K) ℝ) ^ Function.update k q j b =
        MvPolynomial.X q ^ j * ∏ b ∈ Finset.univ.erase q, MvPolynomial.X b ^ k b := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), ite_eq_left rfl, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2, Finset.prod_congr rfl fun b hb => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hb), map_zero, add_zero]]
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [h1, polyVal_sum, shiftVal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GaussCert.polyVal_C_mul, polyVal_prod_X]
  congr 1
  · push_cast; ring
  · congr 1
    funext b
    by_cases h : b = q
    · subst h; simp [shiftLab]
    · simp [shiftLab, h]

end QED.DimReg.GaussForm

namespace QED.FourLoop.SetThree.Num

/-- The entry `j` of the momentum of a denominator. -/
@[expose] def lineZ (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (h : Fin 9) : Fin 4 → ℤ :=
  Fin.snoc (α := fun _ => ℤ) (L h) (e h)

/-- The variables of a sector are the denominators of a family with a massive photon. -/
@[expose] def Fits (vars : List Var) (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (p : Fin 9) : Prop :=
  ∀ h : Fin 9, (∀ a b : Fin 4, (vars.getD h ⟨0, 0, [], []⟩).mat a b =
    2 * (lineZ L e h a * lineZ L e h b)) ∧ (vars.getD h ⟨0, 0, [], []⟩).a = e h ^ 2 ∧
      (vars.getD h ⟨0, 0, [], []⟩).b = if h = p then 1 else 0

/-- The form of a sector. -/
theorem Fits.form_eq {vars : List Var} {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {p : Fin 9}
    (H : Fits vars L e p) (T : ℝ) :
    (⟨fun h => Matrix.of fun i j => ((vars.getD h ⟨0, 0, [], []⟩).mat i j : ℝ) / 2,
      fun h => (vars.getD h ⟨0, 0, [], []⟩).a + (vars.getD h ⟨0, 0, [], []⟩).b * T⟩ :
        GaussForm 3 9) = massForm L e p T := by
  have h1 (h : Fin 9) (a : Fin 4) : lineVec L e h a = (lineZ L e h a : ℝ) := by
    refine Fin.lastCases ?_ (fun a => ?_) a
    · rw [lineVec, lineZ, Fin.snoc_last, Fin.snoc_last]
    · rw [lineVec, lineZ, Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [massForm, GaussForm.mk.injEq]
  refine ⟨funext fun h => ?_, funext fun h => ?_⟩
  · ext a b
    have h2 : (lineForm L e).B h a b = lineVec L e h a * lineVec L e h b :=
      Matrix.vecMulVec_apply _ _ _ _
    rw [Matrix.of_apply, (H h).1, h2, h1, h1]
    push_cast
    ring
  · rw [(H h).2.1, (H h).2.2]
    split_ifs <;> simp

/-- The factors of the inserted denominators: `k b` times the operator which lowers the power `b`,
for `b = p` minus the squared mass. -/
@[expose] def massForms (p : Fin 9) (k : Fin 9 → ℕ) : List Lin :=
  (List.finRange 9).flatMap fun b => List.replicate (k b) ⟨[(b, 1)], 0, 0, if b = p then -1 else 0⟩

/-- The monomials of a polynomial in the dimension, times a number. -/
@[expose] def polyD2 (c : ℤ) : ℕ → Poly → List (ℕ × ℕ × ℤ)
  | _, [] => []
  | i, a :: l => (i, 0, c * a) :: polyD2 c (i + 1) l

/-- **The labels of a density with the massive photon `p`**, as terms of the left side of a
reduction. -/
@[expose] def massTgt (p : Fin 9) (νL : List ℤ) (sg : List ℤ → ℤ) (labels : LinComb) : List Tgt :=
  labels.map fun t => (polyD2 (sg t.1) 0 t.2, massForms p (gPow νL t.1))

theorem evL_polyD2 (c : ℤ) (x y : ℂ) : ∀ (l : Poly) (i : ℕ),
    evL (polyD2 c i l) x y = c * (x ^ i * Poly.eval x l)
  | [], i => by simp [polyD2]
  | a :: l, i => by
    rw [polyD2, evL_cons, evL_polyD2 c x y l (i + 1), Poly.eval_cons]
    push_cast
    ring

variable {P : Prob} {d t : ℝ}

theorem prod_massForms (p : Fin 9) (k : Fin 9 → ℕ) :
    ((massForms p k).map fun ℓ => ℓ.poly P t 9).prod =
      ∏ b, (MvPolynomial.X b + MvPolynomial.C (if b = p then -t else 0)) ^ k b := by
  have h (b : Fin 9) : (⟨[(b, 1)], 0, 0, if b = p then -1 else 0⟩ : Lin).poly P t 9 =
      MvPolynomial.X b + MvPolynomial.C (if b = p then -t else 0) := by
    split_ifs <;> simp [Lin.poly, Lin.c₀, Lin.c₁]
  rw [massForms, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  simp only [Function.comp_def, List.map_replicate, List.prod_replicate, h]
  rw [← List.ofFn_eq_map, List.prod_ofFn]

/-- **The value of a density of lifted labels with one massive photon**, by the labels of a sector.
The sector belongs to the family with the massive photon `p`, and `κ` is the label of the powers
`ν` (`hS`). -/
theorem hasVal_massLabels {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {q : ℕ}
    {F : FacetFamily (3 + q)} {S : F.Split} (J : S.Jet 9)
    (hU : ∀ β, gU L β = ZPoly.eval J.U β) (hF : ∀ β, gF L e β = ZPoly.eval J.Φ β)
    {c : ℕ} (hc : 0 < c) (hfix : fixOk (3 + q) 3 c S.U S.Φ = true)
    {ν : Fin (3 + q) → ℕ} (hν : ∀ i, 1 ≤ ν i) {νL : List ℤ}
    (hνL : ∀ b : Fin 9, J.pow (fun i => ν i) b = νL.getD b 0)
    {labels : LinComb} (hl : labelsOk labels νL = true) (sg : List ℤ → ℤ)
    {f : (Fin (3 + q) → ℝ) → ℂ}
    (hf : ∀ α, (∀ i, 0 < α i) → f α = (∏ i, (α i : ℂ) ^ (ν i - 1)) *
      gGauss L e d (mellinZeroExtend J.g α) * (labels.map fun t => Poly.eval (d : ℂ) t.2 *
        (sg t.1 : ℂ) * (gInsPow (gPow νL t.1) (gGauss L e d) (mellinZeroExtend J.g α) /
          gGauss L e d (mellinZeroExtend J.g α))).sum) (h0 : 0 < d) (p : Fin 3)
    (hv : (massForm L e (J.g (Fin.castAdd q p)) t).Valued J.g d (-1)) {κ : ℕ}
    (hS : ∀ ls, prodVal P d t ls κ = (massForm L e (J.g (Fin.castAdd q p)) t).polyVal J.g d (-1)
      (toVec 9 νL) (ls.map fun ℓ => ℓ.poly P t 9).prod) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(t * a p)) : ℂ) *
        ∫ y in orth (Fin q), f (Fin.append a y))
      ((∏ i, Complex.Gamma (ν i)) * ((massTgt (J.g (Fin.castAdd q p)) νL sg labels).map fun u =>
        evL u.1 (d : ℂ) (t : ℂ) * prodVal P d t u.2 κ).sum) := by
  refine (congrArg (HasVal _) ?_).mpr (hasVal_massRho J hU hF hc hfix hν hνL hl sg hf h0 p hv)
  rw [massTgt, List.map_map]
  refine congrArg (_ * ·) (congrArg List.sum (List.map_congr_left fun u hu => ?_))
  simp only [Function.comp_apply]
  rw [evL_polyD2, hS, prod_massForms, ← GaussForm.polyVal_shift, pow_zero, one_mul,
    mul_comm (sg u.1 : ℂ)]
  refine congrArg (_ * GaussForm.polyVal _ _ _ _ · _) ?_
  funext b
  have h := List.all_eq_true.1 hl u hu
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  have h1 := h.1 b
  simp only [gPow, toVec]
  omega

end QED.FourLoop.SetThree.Num

end
