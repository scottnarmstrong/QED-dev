/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeF3c
import QED.ChainProof.SetEThreeShift
import QED.ChainProof.SetEThreeFubBound
import QED.ChainProof.SetEThreeFubSwap
import QED.ChainProof.SetECtProjTwoPv
import QED.ThreeLoopE.SetETraceCheckMain

/-!
# The Schwinger form of a family, from its table of powers

A family has the photon lines `0, 1, 2`, the electron lines `3, …, n - 1` and denominators which
occur only in the numerator. For its powers `ν` on the first `n` lines:

* `schwingerForm_of_table`: the field `schwinger` of `SetEThreeOpen`, with the parametrization
  `extT`, the weight `wT ν α = ∏ αᵢ ^ (νᵢ - 1) / (νᵢ - 1)!`, the signs `sgT` and the powers `kkT ν`.
  The factorials come from the Schwinger integrals. The hypotheses are two finite checks: the table
  (`FamTable`), and that no label has a power above `ν` (`labelOkT`).
* `densThree_eq_bare`: the density is `∏ 1 / (νᵢ - 1)!` times the bare density of the lifted labels.
* `familyDiagLink_of_bare`: the link of the family, from `ContourForm` only, which `contourForm`
  proves in `SetEThreeContour.lean`.
-/

@[expose] public section

open Complex MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.Algebra.DiracTrace
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEShp (setERegulator setEConst)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

variable {n : ℕ}

/-! ### The data of a family -/

/-- The powers of the nine denominators: `0` on those of the numerator. -/
def nuT (ν : Fin n → ℕ) (i : Fin 9) : ℕ := if h : i.val < n then ν ⟨i.val, h⟩ else 0

/-- The nine parameters: `0` on the denominators of the numerator. -/
def extT (α : Fin n → ℝ) (i : Fin 9) : ℝ := if h : i.val < n then α ⟨i.val, h⟩ else 0

/-- The photon parameters. -/
def phT (n : ℕ) : Finset (Fin n) := {i | i.val < 3}

/-- The open orthant. -/
def posT (n : ℕ) : Set (Fin n → ℝ) := {α | ∀ i, 0 < α i}

theorem measurableSet_posT (n : ℕ) : MeasurableSet (posT n) := by
  simp only [posT, Set.ofPred_forall]
  exact .iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- The constant of the weight, `∏ 1 / Γ(νᵢ)`. -/
noncomputable def facT (ν : Fin n → ℕ) : ℂ := (∏ i, ((ν i - 1).factorial : ℂ))⁻¹

/-- The weight of the Schwinger parameters. -/
noncomputable def wT (ν : Fin n → ℕ) (α : Fin n → ℝ) : ℂ := facT ν * ∏ i, (α i : ℂ) ^ (ν i - 1)

/-- The powers of the denominators in the numerator, for a label lifted to `ν`. -/
def kkT (ν : Fin n → ℕ) (t : List ℤ) (i : Fin 9) : ℕ := ((nuT ν i : ℤ) - t.getD i.val 0).toNat

/-- The sign between the two metric conventions. -/
def sgT (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- **The table of a family**: `n` lines, photons `0, 1, 2` with power `1`, electrons above. -/
structure FamTable (f : Fin 10) (ν : Fin n → ℕ) : Prop where
  three_le : 3 ≤ n
  le_nine : n ≤ 9
  pos : ∀ i, 1 ≤ ν i
  phot : ∀ i, i.val < 3 → ν i = 1
  mass : ∀ i : Fin 9, seTraceMassSq f i = 1 ↔ 3 ≤ i.val ∧ i.val < n

/-- The powers of a label are at most `ν`, and its sign is `sgT`. -/
def labelOkT (ν : Fin n → ℕ) (t : List ℤ × Poly) : Bool :=
  decide (∀ i : Fin 9, t.1.getD i.val 0 ≤ nuT ν i) &&
    decide (∏ i : Fin 9, (-1 : ℤ) ^ (t.1.getD i.val 0).natAbs = sgT t.1)

/-! ### The labels over the common denominator -/

theorem evalKira_mulT {ν : Fin n → ℕ} {D : Fin 9 → ℂ} (hD : ∀ i, D i ≠ 0) {t : List ℤ × Poly}
    (ht : labelOkT ν t = true) : seTraceEvalKiraLabel D t.1 * ∏ i, D i ^ nuT ν i =
      (sgT t.1 : ℂ) * ∏ i, D i ^ kkT ν t.1 i := by
  simp only [labelOkT, Bool.and_eq_true, decide_eq_true_eq] at ht
  rw [← ht.2, Int.cast_prod, ← Finset.prod_mul_distrib]
  change (∏ i : Fin 9, (-D i) ^ (-(t.1.getD i.val 0))) * _ = _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [kira_factor (hD i) (ht.1 i), kkT]; push_cast; rfl

theorem eval_labelsT (f : Fin 10) {ν : Fin n → ℕ} (h : (labelsThree f).all (labelOkT ν) = true)
    {D : Fin 9 → ℂ} (hD : ∀ i, D i ≠ 0) :
    LinComb.eval (seTraceEvalKiraLabel D) 4 (labelsThree f) * ∏ i, D i ^ nuT ν i =
      MvPolynomial.eval D (numThree f (fun t => (sgT t : ℂ)) (kkT ν)) := by
  rw [eval_numThree]
  replace h := List.all_eq_true.1 h
  generalize labelsThree f = T at h
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [LinComb.eval_cons, List.map_cons, List.sum_cons, add_mul,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx), mul_assoc,
      evalKira_mulT hD (h t List.mem_cons_self), mul_assoc]

/-! ### Products over the lines -/

namespace FamTable

variable {f : Fin 10} {ν : Fin n → ℕ} (T : FamTable f ν)
include T

/-- A product over the `n` lines as a product over the nine denominators. -/
theorem prod_lines (F : Fin 9 → ℂ) (hF : ∀ i : Fin 9, n ≤ i.val → F i = 1) :
    ∏ i : Fin n, F (i.castLE T.le_nine) = ∏ i, F i :=
  Fintype.prod_of_injective _ (Fin.castLE_injective _) _ _ (fun i hi => hF i (not_lt.1 fun h =>
    hi ⟨⟨i.val, h⟩, rfl⟩)) fun _ => rfl

theorem prod_photons (F : Fin 9 → ℂ) : ∏ i ∈ phT n, F (i.castLE T.le_nine) =
    ∏ c : Fin 3, F (c.castLE (by decide)) := by
  rw [phT, Finset.prod_filter]
  refine (T.prod_lines (fun i => if i.val < 3 then F i else 1) fun i hi =>
    ite_eq_right (not_lt.2 (T.three_le.trans hi))).trans ?_
  exact (Fintype.prod_of_injective (Fin.castLE (by decide : 3 ≤ 9)) (Fin.castLE_injective _)
    (fun c => F (c.castLE (by decide))) (fun i : Fin 9 => if i.val < 3 then F i else 1)
    (fun i hi => ite_eq_right fun h => hi ⟨⟨i.val, h⟩, rfl⟩) fun c => (ite_eq_left c.2).symm).symm

theorem prod_electrons (F : Fin 9 → ℂ) : ∏ i ∈ (phT n)ᶜ, F (i.castLE T.le_nine) =
    ∏ i with seTraceMassSq f i = 1, F i := by
  rw [phT, Finset.compl_filter, Finset.prod_filter, Finset.prod_filter]
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
    ((T.prod_lines (fun i => if ¬ i.val < 3 ∧ i.val < n then F i else 1) fun i hi =>
      ite_eq_right fun h => absurd h.2 (not_lt.2 hi)).trans (Finset.prod_congr rfl fun i _ => ?_))
  · simp [i.2]
  · simp only [T.mass, not_lt]

theorem prod_pow (D : Fin 9 → ℂ) : ∏ i, D i ^ nuT ν i =
    (∏ c : Fin 3, D (c.castLE (by decide))) * ∏ i with seTraceMassSq f i = 1, D i ^ nuT ν i := by
  rw [← T.prod_lines _ fun i hi => by rw [nuT, dite_eq_right (not_lt.2 hi), pow_zero],
    ← Finset.prod_mul_prod_compl (phT n), T.prod_photons fun i => D i ^ nuT ν i,
    T.prod_electrons fun i => D i ^ nuT ν i]
  refine congrArg (· * _) (Finset.prod_congr rfl fun c _ => ?_)
  have h : c.val < n := c.2.trans_le T.three_le
  simp [nuT, h, T.phot ⟨c.val, h⟩ c.2]

theorem sum_lines (α : Fin n → ℝ) (D : Fin 9 → ℂ) :
    ∑ i : Fin n, (α i : ℂ) * D (i.castLE T.le_nine) = ∑ i, (extT α i : ℂ) * D i :=
  Fintype.sum_of_injective _ (Fin.castLE_injective T.le_nine) _ _ (fun i hi => by
    rw [extT, dite_eq_right fun h => hi ⟨⟨i.val, h⟩, rfl⟩, ofReal_zero, zero_mul]) fun i => by
      simp [extT]

theorem extT_mem {α : Fin n → ℝ} (hα : α ∈ posT n) : extT α ∈ gaussDom :=
  mem_gaussDom (fun i => by unfold extT; split_ifs; exacts [(hα _).le, le_rfl]) fun c => by
    have h : c.val < n := c.2.trans_le T.three_le
    simpa [extT, h] using hα ⟨c.val, h⟩

/-- `kernThree` over the `n` lines. -/
theorem kernThree_eq (lam Lam : ℝ) (P : MvPolynomial (Fin 9) ℂ) (D : Fin 9 → ℂ) :
    kernThree f (nuT ν) lam Lam P D = MvPolynomial.eval D P *
      ((∏ i ∈ phT n, ((D (i.castLE T.le_nine) + (lam : ℂ) ^ 2)⁻¹ -
        (D (i.castLE T.le_nine) + (Lam : ℂ) ^ 2)⁻¹)) *
          ∏ i ∈ (phT n)ᶜ, (D (i.castLE T.le_nine) ^ ν i)⁻¹) := by
  rw [kernThree, T.prod_photons fun i => (D i + (lam : ℂ) ^ 2)⁻¹ - (D i + (Lam : ℂ) ^ 2)⁻¹,
    ← T.prod_electrons fun i => (D i ^ nuT ν i)⁻¹]
  simp [nuT]

/-- The integrand of the family over its denominators. -/
theorem unitThree_eq (hl : (labelsThree f).all (labelOkT ν) = true) (lam Lam : ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (hD : ∀ i, denW f (fun s => cx (ℓ s)) i ≠ 0) : unitThree f lam Lam ℓ =
      kernThree f (nuT ν) lam Lam (numThree f (fun t => (sgT t : ℂ)) (kkT ν))
        (denW f fun s => cx (ℓ s)) := by
  have hp : ∀ c : Fin 3, dotV (cx (ℓ c)) (cx (ℓ c)) * QED.TwoLoop.Insertion.photonScalar lam Lam 0
      (ℓ c) = denW f (fun s => cx (ℓ s)) (c.castLE (by decide)) *
        ((denW f (fun s => cx (ℓ s)) (c.castLE (by decide)) + (lam : ℂ) ^ 2)⁻¹ -
          (denW f (fun s => cx (ℓ s)) (c.castLE (by decide)) + (Lam : ℂ) ^ 2)⁻¹) := fun c => by
    have h : ((Minkowski.dot (ℓ c) (ℓ c) : ℝ) : ℂ) = dotV (cx (ℓ c)) (cx (ℓ c)) := by
      simp [Minkowski.dot, dotV, cx]
    rw [show denW f (fun s => cx (ℓ s)) (c.castLE (by decide)) = dotV (cx (ℓ c)) (cx (ℓ c)) from
      den_photon f _ c]
    simp [QED.TwoLoop.Insertion.photonScalar, h]
  rw [kernThree, ← eval_labelsT f hl hD, T.prod_pow, unitThree]
  simp only [hp, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  change _ * LinComb.eval (seTraceEvalKiraLabel (denW f fun s => cx (ℓ s))) 4 _ = _
  have h0 : ∏ i with seTraceMassSq f i = 1, denW f (fun s => cx (ℓ s)) i ^ nuT ν i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hD i)
  field_simp

/-- **The Schwinger form of a family.** -/
theorem schwingerForm (hl : (labelsThree f).all (labelOkT ν) = true) {P₀ : Params}
    (hm : 0 < P₀.m) : SchwingerForm P₀ f (phT n) (posT n) extT (wT ν)
      (fun t => (sgT t : ℂ)) (kkT ν) := by
  intro mγ Λ hmγ hΛ _ β hβ R v hR hv
  set P := numThree f (fun t => (sgT t : ℂ)) (kkT ν) with hP
  have hlt : mγ / P₀.m < Λ / P₀.m := div_lt_div_of_pos_right hΛ hm
  obtain ⟨hint, hval⟩ := contourValue_kern f (nuT ν) hlt P hβ hv fun ℓ hD =>
    (hR ℓ hD).trans (T.unitThree_eq hl _ _ ℓ hD)
  obtain ⟨C, -, hb⟩ := exists_contour_bound f (div_pos hmγ hm) hlt hβ
  have hcD : ∀ i, Continuous fun k => denW f (shiftPt I β k) i := fun i =>
    continuous_iff_continuousAt.2 fun k => (analyticAt_denW f i _).continuousAt.comp
      (continuous_shiftPt I β).continuousAt
  simp only [T.kernThree_eq] at hint hval
  have h := integral_schwinger_swap (phT n) ν T.pos
    (fun i hi => T.phot i (Finset.mem_filter.1 hi).2) hm hmγ hΛ
    (N := fun k => MvPolynomial.eval (denW f (shiftPt I β k)) P)
    (D := fun k i => denW f (shiftPt I β k) (i.castLE T.le_nine)) (C := C)
    ((MvPolynomial.continuous_eval P).comp (continuous_pi hcD)).measurable
    (fun i => (hcD _).measurable) (fun k i hi => (hb k).1 _ ((T.mass _).2
      ⟨not_lt.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), i.2⟩))
    (fun k i hi s hs => (hb k).2 ⟨i.val, (Finset.mem_filter.1 hi).2⟩ s hs) hint
  have h1 : (∏ i, ((ν i - 1).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [hval, (eq_inv_mul_iff_mul_eq₀ h1).2 h, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun (measurableSet_posT n) fun α hα => ?_
  simp only [T.sum_lines, integral_shift_gauss f (T.extT_mem hα), hP,
    integral_numThree f _ _ (T.extT_mem hα), densThree, wT, facT]
  ring

end FamTable

/-! ### The density and the link -/

/-- The Gaussian integral of the trace in a routing where all electron momenta have the opposite
sign. -/
theorem gGauss_of_lines (f : Fin 10) {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
    (hL : ∀ i a b, lineCo f i a * lineCo f i b = L i a * L i b)
    (he : ∀ i a, extCo f i * lineCo f i a = -(e i * L i a)) (d : ℂ) :
    gGauss (lineCo f) (extCo f) d = gGauss L e d := by
  funext β
  have h1 : gMat (lineCo f) β = gMat L β := by
    ext a b
    simp only [gMat, Matrix.of_apply, ← Int.cast_mul, hL]
  have h2 : gVec (lineCo f) (extCo f) β = -gVec L e β := by
    ext a
    simp only [gVec, Pi.neg_apply, ← Finset.sum_neg_distrib, ← Int.cast_mul, he, Int.cast_neg,
      mul_neg]
  simp only [gGauss, gU, gF, h1, h2, Matrix.mulVec_neg, neg_dotProduct_neg]

/-- **The density is `∏ 1 / Γ(νᵢ)` times the bare density** of any list `T` of labels with the same
value at `d = 4`: powers of the parameters, Gaussian integral `G`, mean of the lifted labels. -/
theorem densThree_eq_bare (f : Fin 10) (ν : Fin n → ℕ) {T : LinComb}
    (hT : ∀ J : List ℤ → ℂ, LinComb.eval J 4 T = LinComb.eval J 4 (labelsThree f))
    {G : (Fin 9 → ℝ) → ℂ} {α : Fin n → ℝ} (hG : G (extT α) ≠ 0) :
    densThree f extT (wT ν) (fun t => (sgT t : ℂ)) (kkT ν) G α =
      facT ν * ((∏ i, (α i : ℂ) ^ (ν i - 1)) * G (extT α) * (T.map fun t =>
        Poly.eval 4 t.2 * (sgT t.1 : ℂ) * (gInsPow (kkT ν t.1) G (extT α) / G (extT α))).sum) := by
  have h : ∀ T : LinComb, ∀ g : List ℤ → ℂ, (T.map fun t => Poly.eval 4 t.2 * (sgT t.1 : ℂ) *
      g t.1).sum = LinComb.eval (fun l => (sgT l : ℂ) * g l) 4 T := fun T g => by
    induction T with
    | nil => rfl
    | cons t T ih => rw [List.map_cons, List.sum_cons, ih, LinComb.eval_cons, mul_assoc]
  rw [densThree, wT, h _ fun l => gInsPow (kkT ν l) G (extT α), ← hT, ← h, mul_assoc, mul_assoc,
    ← List.sum_map_mul_left (f := fun t : List ℤ × Poly => Poly.eval 4 t.2 * (sgT t.1 : ℂ) *
      (gInsPow (kkT ν t.1) G (extT α) / G (extT α)))]
  exact congrArg (fun x => facT ν * (_ * x)) (congrArg List.sum
    (List.map_congr_left fun t _ => by field_simp))

/-- **The link of a family, conditional on the contour part only.** Its density is `z` times a bare
density `B`, and the value of the diagrams is `setEConst 4 * z` times the regulated integral
of `B`. -/
theorem familyDiagLink_of_bare {f : Fin 10} {ν : Fin n → ℕ} (T : FamTable f ν)
    (hl : (labelsThree f).all (labelOkT ν) = true) {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (H : ContourForm P₀ f) {B : (Fin n → ℝ) → ℂ} {z : ℂ}
    (hB : ∀ α ∈ posT n, densThree f extT (wT ν) (fun t => (sgT t : ℂ)) (kkT ν)
      (gGauss (lineCo f) (extCo f) 4) α = z * B α) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = setEConst 4 * z *
      ∫ α in posT n, (setERegulator (phT n) P₀.m (mγ, Λ) α : ℂ) * B α) :
    FamilyDiagLink P₀ f a := by
  refine familyDiagLink_of_open he hm ⟨H, T.schwingerForm hl hm⟩ (measurableSet_posT n)
    (fun _ hα => T.extT_mem hα) fun mγ Λ h1 h2 h3 => ?_
  rw [ha mγ Λ h1 h2 h3, mul_assoc, ← integral_const_mul]
  exact congrArg _ (setIntegral_congr_fun (measurableSet_posT n) fun α hα => by
    simp only [hB α hα, mul_left_comm])

end QED.ChainProof.SetEThree

end
