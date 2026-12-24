/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjOnePv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The two-loop counterterm classes as parametric integrals

For the skeleton `s`, `twoS Q s` is a line list with the electron denominators of `seCtDen2 s` to the
powers `3, 3, 3` (`s = 0`, 13 lines) or `4, 3, 0` (`s = 1`, 11 lines) and the two regulated lines of
each photon. `twoP Q s c` is the sum over the target lists of products of the denominators as
polynomials in the momenta, and

`twoP Q s c / ∏ D = linkTwoK Q k₁ k₂ * ∑ₙ c n * seCtTarget2 s n k₁ k₂`.

The degree condition holds term by term: it is a check of the labels of the target lists
(`tgChk_two`). The limits at zero transfer of the canonical Pauli projections of the classes `seTwoG`
and `seTwoF` of a skeleton are `e⁻¹ m⁸ twoPv …` (`tendsto_twoG`, `tendsto_twoF`), for positive electron
mass, photon mass and `Λ`, without other hypotheses.

For `s = 1` the denominator `(k₁ + k₂)²` is massless. It occurs only in numerators, but the trace
identities need it to be nonzero; this holds near almost every point of the contour
(`ContourValue.eq_pvL_ae`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Matrix
open QED.WickModel QED.TwoLoop.Enumeration
open QED.Algebra.DiracTrace (dotV)
open QED.Algebra.IBPCert
open QED.TwoLoop.Insertion (photonScalar)
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert
open QED.ThreeLoopD.SetDTrace (sdUnitRestMomentum)
open QED.Integration.LoopParam (pvL)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtLine
open QED.ChainProof.SetEEnum
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.ChainProof.SetEFixed (EntryLim)

namespace QED.ChainProof.SetECtProj

/-! ### Representations near almost every point -/

/-- `ContourValue.eq_pvL` for a representation of `R` near almost every point of the contour. -/
theorem ContourValue.eq_pvL_ae {L : ℕ} {β : Fin L → ℝ} {R : (Fin L → Fin 4 → ℝ) → ℂ} {v : ℂ}
    (h : ContourValue β R v) {m : ℕ} {S : ProjLines L (Fin (m + 1))}
    {P : MvPolynomial (Fin L × Fin 4) ℂ} (hb : S.Gap β)
    (hdeg : P.totalDegree + 4 * L < 2 * (m + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, (S.row i s : ℝ) * y s = 0) → y = 0)
    (hP : ∀ᵐ ℓ : Fin L → Fin 4 → ℝ, ∀ᶠ a : ℝ in 𝓝[≠] 0,
      (∀ i, S.den 0 0 0 (fun s => cx (realPt a β ℓ s)) i ≠ 0) →
        S.polyF P (fun s => cx (realPt a β ℓ s)) = R (realPt a β ℓ)) :
    v = pvL S.α S.q S.M P := by
  obtain ⟨F, hF, hR, hint, rfl⟩ := h
  have hae : ∀ᵐ ℓ : Fin L → Fin 4 → ℝ, F (shiftPt I β ℓ) = S.polyF P (shiftPt I β ℓ) := by
    filter_upwards [ae_energy_ne_zero, hP] with ℓ hℓ hPℓ
    obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb ℓ
    refine continuation_unique (hF ℓ) ⟨δ, hδ, fun a ha =>
      ProjLines.analyticAt_polyF (hD a ha)⟩ ?_
    have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < δ := nhdsWithin_le_nhds
      ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ))
    filter_upwards [hR ℓ hℓ, hPℓ, hev] with a h1 h2 h3
    have h4 := hD a (by simpa using h3)
    rw [h1]
    rw [shiftPt_ofReal] at h4 ⊢
    exact (h2 h4).symm
  rw [integral_congr_ae hae]
  exact ProjLines.integral_eq_pvL hb hdeg hspan (hint.congr hae)

/-- Near almost every point of the contour `k⁰ = σ + i k⁴`, `(k₁ + k₂)² ≠ 0`. -/
theorem ae_dotV_add_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : ∀ᵐ ℓ : Fin 2 → Fin 4 → ℝ,
    ∀ᶠ a : ℝ in 𝓝[≠] 0, dotV (cx (realPt a (fun _ => σ) ℓ 0 + realPt a (fun _ => σ) ℓ 1))
      (cx (realPt a (fun _ => σ) ℓ 0 + realPt a (fun _ => σ) ℓ 1)) ≠ 0 := by
  have h0 : ∀ᵐ ℓ : Fin 2 → Fin 4 → ℝ, ℓ 0 0 + ℓ 1 0 ≠ 0 := by
    let f : (Fin 2 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun ℓ => ℓ 0 0 + ℓ 1 0
        map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by simp [mul_add] }
    have h : LinearMap.ker f ≠ ⊤ := fun h => by
      have h1 : (fun _ _ => (1 : ℝ)) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
      have h2 : (1 : ℝ) + 1 = 0 := h1
      norm_num at h2
    exact measure_mono_null (fun ℓ hℓ => by simpa [f] using hℓ)
      (Measure.addHaar_submodule volume _ h)
  filter_upwards [h0] with ℓ hℓ
  have h1 := eventually_dotV_ne_zero (β := fun _ : Fin 1 => 2 * σ)
    (ℓ := fun _ => ℓ 0 + ℓ 1) (fun _ => mul_ne_zero two_ne_zero hσ) (fun _ => hℓ)
  filter_upwards [h1] with a ha
  convert ha 0 using 3 <;>
  · funext μ
    refine Fin.cases ?_ (fun j => ?_) μ <;> simp [realPt]
    ring

/-! ### Target lists as polynomials -/

section Target

variable {ι : Type*}

/-- `(∏ᵢ dᵢ ^ mx i)` times the combination `T`, as a polynomial in the denominators. -/
noncomputable def tgPoly (d : Fin 5 → MvPolynomial ι ℂ) (mx : Fin 5 → ℕ) (T : LinComb) :
    MvPolynomial ι ℂ :=
  (T.map fun t => .C (Poly.eval 4 t.2 * ∏ i : Fin 5, (-1) ^ (t.1.getD i.val 0).natAbs) *
    ∏ i : Fin 5, d i ^ ((mx i : ℤ) - t.1.getD i.val 0).toNat).sum

/-- The labels are at most `mx`, and every term has at most `N` factors. -/
def tgChk (mx : Fin 5 → ℕ) (N : ℕ) (T : LinComb) : Bool :=
  T.all fun t => decide (∀ i : Fin 5, t.1.getD i.val 0 ≤ mx i) &&
    decide (∑ i : Fin 5, ((mx i : ℤ) - t.1.getD i.val 0).toNat ≤ N)

variable {d : Fin 5 → MvPolynomial ι ℂ} {mx : Fin 5 → ℕ} {N : ℕ}

theorem tgPoly_degree (hd : ∀ i, (d i).totalDegree ≤ 2) :
    ∀ T : LinComb, tgChk mx N T = true → (tgPoly d mx T).totalDegree ≤ 2 * N
  | [], _ => by simp [tgPoly]
  | t :: T, h => by
    simp only [tgChk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    simp only [tgPoly, List.map_cons, List.sum_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (tgPoly_degree hd T h2))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ i : Fin 5, ((mx i : ℤ) - t.1.getD i.val 0).toNat * 2 :=
          Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
            (Nat.mul_le_mul_left _ (hd i))
      _ ≤ 2 * N := by rw [← Finset.sum_mul]; omega

theorem kira_factor {x : ℂ} (hx : x ≠ 0) {l : ℤ} {n : ℕ} (h : l ≤ n) :
    (-x) ^ (-l) * x ^ n = (-1) ^ l.natAbs * x ^ ((n : ℤ) - l).toNat := by
  have h1 : (-1 : ℂ) ^ (-l) = (-1) ^ l.natAbs := by
    rcases Int.natAbs_eq l with e | e
    · conv_lhs => rw [e]
      rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    · conv_lhs => rw [e]
      rw [neg_neg, zpow_natCast]
  rw [neg_eq_neg_one_mul, mul_zpow, h1, mul_assoc, ← zpow_natCast x n, ← zpow_add₀ hx,
    ← zpow_natCast x (Int.toNat _), Int.toNat_of_nonneg (by omega)]
  congr 2
  ring

theorem tgPoly_eval {w : ι → ℂ} {D : Fin 5 → ℂ} (hw : ∀ i, MvPolynomial.eval w (d i) = D i)
    (hD : ∀ i, D i ≠ 0) : ∀ T : LinComb, tgChk mx N T = true →
      MvPolynomial.eval w (tgPoly d mx T) =
        LinComb.eval (seCtEvalKira D) 4 T * ∏ i, D i ^ mx i
  | [], _ => by simp [tgPoly]
  | t :: T, h => by
    simp only [tgChk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, -⟩, h2⟩ := h
    change MvPolynomial.eval w (_ + tgPoly d mx T) = _
    rw [map_add, tgPoly_eval hw hD T h2, LinComb.eval_cons, add_mul]
    congr 1
    simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, hw]
    rw [mul_assoc, mul_assoc, seCtEvalKira, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (kira_factor (hD i) (h1 i)).symm)

end Target

theorem linComb_eval_append (J : List ℤ → ℂ) (x : ℂ) : ∀ S T : LinComb,
    LinComb.eval J x (S ++ T) = LinComb.eval J x S + LinComb.eval J x T
  | [], T => by simp
  | t :: S, T => by
    rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, linComb_eval_append J x S T,
      add_assoc]

/-- The completed target lists of the two skeletons. -/
noncomputable def tgTwo (s n : Fin 2) : LinComb :=
  ![![f2aV0pTarget ++ ctF2aV0Rem, f2aV1pTarget ++ ctF2aV1Rem],
    ![f2bV0pTarget ++ ctF2bV0Rem, f2bV1pTarget ++ ctF2bV1Rem]] s n

theorem target2_eq (s n : Fin 2) (k₁ k₂ : Fin 4 → ℂ) :
    seCtTarget2 s n k₁ k₂ = LinComb.eval (seCtEvalKira (seCtDen2 s k₁ k₂)) 4 (tgTwo s n) := by
  fin_cases s <;> fin_cases n <;> exact (linComb_eval_append _ _ _ _).symm

/-- The powers of the five denominators. -/
def mxTwo (s : Fin 2) : Fin 5 → ℕ := ![![1, 1, 3, 3, 3], ![1, 1, 4, 3, 0]] s

theorem tgChk_two : ∀ s n, tgChk (mxTwo s) (![8, 6] s) (tgTwo s n) = true := by decide +kernel

/-! ### The denominators as polynomials -/

/-- The component `μ` of `r₀ k₁ + r₁ k₂ + q`. -/
noncomputable def linP (r : Fin 2 → ℤ) (q : Fin 4 → ℝ) (μ : Fin 4) :
    MvPolynomial (Fin 2 × Fin 4) ℂ :=
  .C (r 0 : ℂ) * .X (0, μ) + .C (r 1 : ℂ) * .X (1, μ) + .C (q μ : ℂ)

/-- `(r₀ k₁ + r₁ k₂ + q)² + M`. -/
noncomputable def denP (r : Fin 2 → ℤ) (q : Fin 4 → ℝ) (M : ℂ) : MvPolynomial (Fin 2 × Fin 4) ℂ :=
  -(linP r q 0) ^ 2 + ∑ j : Fin 3, linP r q j.succ ^ 2 + .C M

theorem denP_degree (r : Fin 2 → ℤ) (q : Fin 4 → ℝ) (M : ℂ) : (denP r q M).totalDegree ≤ 2 := by
  have h1 : ∀ μ, (linP r q μ).totalDegree ≤ 1 := fun μ => by
    have h : ∀ (a : ℂ) j, (MvPolynomial.C a * MvPolynomial.X j :
        MvPolynomial (Fin 2 × Fin 4) ℂ).totalDegree ≤ 1 := fun a j =>
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (h _ _) (h _ _))) (by simp))
  have h2 : ∀ μ, (linP r q μ ^ 2).totalDegree ≤ 2 := fun μ =>
    (MvPolynomial.totalDegree_pow _ _).trans (by have := h1 μ; omega)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
    (max_le ?_ (MvPolynomial.totalDegree_finsetSum_le fun j _ => h2 _))) (by simp))
  rw [MvPolynomial.totalDegree_neg]
  exact h2 0

theorem denP_eval (r : Fin 2 → ℤ) (q : Fin 4 → ℝ) (M : ℂ) (k : Fin 2 → Fin 4 → ℝ) :
    MvPolynomial.eval (fun j => cx (k j.1) j.2) (denP r q M) =
      dotV (cx (r 0 • k 0 + r 1 • k 1 + q)) (cx (r 0 • k 0 + r 1 • k 1 + q)) + M := by
  simp [denP, linP, ProjLines.dotV_self, cx]

/-- The denominators of `seCtDen2 s` as polynomials. -/
noncomputable def dTwo (s : Fin 2) (i : Fin 5) : MvPolynomial (Fin 2 × Fin 4) ℂ :=
  denP (![![1, 0], ![0, 1], ![-1, 0], ![-1, -1], ![![0, -1], ![1, 1]] s] i)
    (![0, 0, restU, restU, ![restU, 0] s] i) (![0, 0, 1, 1, ![1, 0] s] i)

theorem dTwo_eval (s : Fin 2) (k : Fin 2 → Fin 4 → ℝ) (i : Fin 5) :
    MvPolynomial.eval (fun j => cx (k j.1) j.2) (dTwo s i) =
      seCtDen2 s (cx (k 0)) (cx (k 1)) i := by
  rw [dTwo, denP_eval, seCtDen2, seCtMom2, ← cx_restU]
  congr 1
  have h : ∀ {u v : Fin 4 → ℂ}, u = v → dotV u u = dotV v v := fun h => by rw [h]
  refine h (funext fun μ => ?_)
  fin_cases s <;> fin_cases i <;> simp [cx] <;> ring

/-! ### The line lists -/

/-- The number of lines, minus one. -/
def lineN : Fin 2 → ℕ := ![12, 10]

/-- The types of the lines: `0, 1, 2` for the electron momenta `r - k₁`, `r - k₁ - k₂`, `r - k₂`,
and `3, 4`, `5, 6` for the regulated lines of the two photons. -/
def lineE : (s : Fin 2) → Fin (lineN s + 1) → Fin 7
  | 0 => ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 6]
  | 1 => ![0, 0, 0, 0, 1, 1, 1, 3, 4, 5, 6]

/-- The line list of the skeleton `s`, in units of the mass. -/
noncomputable def twoS (Q : Params) (s : Fin 2) : ProjLines 2 (Fin (lineN s + 1)) where
  row i := ![![-1, 0], ![-1, -1], ![0, -1], ![1, 0], ![1, 0], ![0, 1], ![0, 1]] (lineE s i)
  q i := ![restU, restU, restU, 0, 0, 0, 0] (lineE s i)
  c := 0
  M i := ![1, 1, 1, Q.mγ / Q.m, Q.Λ / Q.m, Q.mγ / Q.m, Q.Λ / Q.m] (lineE s i)

/-- The numerator, for the multipliers `c` of the targets. -/
noncomputable def twoP (Q : Params) (s : Fin 2) (c : Fin 2 → ℂ) : MvPolynomial (Fin 2 × Fin 4) ℂ :=
  .C (-I * (Q.e : ℂ) ^ 5 * ((2 * Real.pi) ^ 8 * (Q.m : ℂ) ^ 4)⁻¹ *
      (((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) / (Q.m : ℂ) ^ 4) ^ 2) *
    ∑ n, .C (c n) * tgPoly (dTwo s) (mxTwo s) (tgTwo s n)

theorem totalDegree_twoP (Q : Params) (s : Fin 2) (c : Fin 2 → ℂ) :
    (twoP Q s c).totalDegree ≤ 2 * ![8, 6] s := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun n _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact tgPoly_degree (fun i => denP_degree _ _ _) _ (tgChk_two s n)

/-- The denominators of the line list at a real momentum. -/
theorem den_twoS (Q : Params) (s : Fin 2) (k : Fin 2 → Fin 4 → ℝ) (i : Fin (lineN s + 1)) :
    (twoS Q s).den 0 0 0 (fun t => cx (k t)) i =
      ![seCtDen2 0 (cx (k 0)) (cx (k 1)) 2, seCtDen2 0 (cx (k 0)) (cx (k 1)) 3,
        seCtDen2 0 (cx (k 0)) (cx (k 1)) 4,
        dotV (cx (k 0)) (cx (k 0)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2,
        dotV (cx (k 0)) (cx (k 0)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2,
        dotV (cx (k 1)) (cx (k 1)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2,
        dotV (cx (k 1)) (cx (k 1)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2] (lineE s i) := by
  have h : ∀ {u v : Fin 4 → ℂ}, u = v → dotV u u = dotV v v := fun h => by rw [h]
  have h1 : (twoS Q s).qx 0 0 (fun t => cx (k t)) i = cx (((twoS Q s).row i 0) • k 0 +
      ((twoS Q s).row i 1) • k 1 + (twoS Q s).q i) := by
    funext μ
    simp [ProjLines.qx, cx, Fin.sum_univ_two, twoS]
  rw [ProjLines.den, h1]
  simp only [twoS, seCtDen2, seCtMom2, ← cx_restU]
  generalize lineE s i = t
  fin_cases t <;> simp <;> exact h (funext fun μ => by simp [cx]; try ring)

theorem prod_lineE (g : Fin 7 → ℂ) (s : Fin 2) : ∏ i, (g (lineE s i))⁻¹ =
    (g 0 ^ mxTwo s 2 * g 1 ^ mxTwo s 3 * g 2 ^ mxTwo s 4)⁻¹ *
      (((g 3)⁻¹ * (g 4)⁻¹) * ((g 5)⁻¹ * (g 6)⁻¹)) := by
  revert s
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change (∏ i : Fin 13, (g (![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 6] i))⁻¹) =
      (g 0 ^ 3 * g 1 ^ 3 * g 2 ^ 3)⁻¹ * _
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  · change (∏ i : Fin 11, (g (![0, 0, 0, 0, 1, 1, 1, 3, 4, 5, 6] i))⁻¹) =
      (g 0 ^ 4 * g 1 ^ 3 * g 2 ^ 0)⁻¹ * _
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring

/-- The photon factor over its two regulated lines. -/
theorem linkPhot_eq {Q : Params} (hm : Q.m ≠ 0) (k : Fin 4 → ℝ)
    (h2 : dotV (cx k) (cx k) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2 ≠ 0)
    (h3 : dotV (cx k) (cx k) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2 ≠ 0) :
    linkPhot Q k = dotV (cx k) (cx k) * (((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) / (Q.m : ℂ) ^ 4 *
      ((dotV (cx k) (cx k) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2)⁻¹ *
        (dotV (cx k) (cx k) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2)⁻¹)) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have e : ((Minkowski.dot (Q.m • k) (Q.m • k) : ℝ) : ℂ) = (Q.m : ℂ) ^ 2 * dotV (cx k) (cx k) := by
    simp only [Minkowski.dot, dotV, cx, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ M : ℝ, (((Minkowski.dot (Q.m • k) (Q.m • k) + M ^ 2 : ℝ) : ℂ) -
      ((0 : ℝ) : ℂ) * I) = (Q.m : ℂ) ^ 2 *
        (dotV (cx k) (cx k) + ((M / Q.m : ℝ) : ℂ) ^ 2) := fun M => by
    rw [ofReal_add, e]
    push_cast
    field_simp
    ring
  rw [linkPhot, photonScalar, e2, e2, mul_inv, mul_inv, ← mul_sub, inv_sub_inv h2 h3,
    div_eq_mul_inv, mul_inv]
  congr 1
  push_cast
  field_simp
  ring

/-- **The polynomial represents the integrand.** -/
theorem polyF_twoP {Q : Params} (hm : Q.m ≠ 0) (s : Fin 2) (c : Fin 2 → ℂ)
    (k : Fin 2 → Fin 4 → ℝ) (hE : ∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0)
    (hD : ∀ i, (twoS Q s).den 0 0 0 (fun t => cx (k t)) i ≠ 0) :
    (twoS Q s).polyF (twoP Q s c) (fun t => cx (k t)) =
      linkTwoK Q (k 0) (k 1) * ∑ n, c n * seCtTarget2 s n (cx (k 0)) (cx (k 1)) := by
  have hph : ∀ t : Fin 2, linkPhot Q (k t) = _ := fun t => linkPhot_eq hm (k t)
    (by
      have h := hD (![![9, 7], ![11, 9]] t s |> fun j : ℕ => Fin.ofNat (lineN s + 1) j)
      rw [den_twoS] at h
      revert h
      fin_cases s <;> fin_cases t <;> exact id)
    (by
      have h := hD (![![10, 8], ![12, 10]] t s |> fun j : ℕ => Fin.ofNat (lineN s + 1) j)
      rw [den_twoS] at h
      revert h
      fin_cases s <;> fin_cases t <;> exact id)
  have hP : MvPolynomial.eval (fun j : Fin 2 × Fin 4 => cx (k j.1) j.2) (twoP Q s c) =
      -I * (Q.e : ℂ) ^ 5 * ((2 * Real.pi) ^ 8 * (Q.m : ℂ) ^ 4)⁻¹ *
        (((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) / (Q.m : ℂ) ^ 4) ^ 2 *
      ((∑ n, c n * seCtTarget2 s n (cx (k 0)) (cx (k 1))) *
        ∏ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ^ mxTwo s i) := by
    rw [twoP, map_mul, MvPolynomial.eval_C, map_sum, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [map_mul, MvPolynomial.eval_C, tgPoly_eval (dTwo_eval s k) hE _ (tgChk_two s n), target2_eq,
      mul_assoc]
  have hL : (∏ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ^ mxTwo s i) *
      ∏ i, ((twoS Q s).den 0 0 0 (fun t => cx (k t)) i)⁻¹ =
      dotV (cx (k 0)) (cx (k 0)) * dotV (cx (k 1)) (cx (k 1)) *
        (((dotV (cx (k 0)) (cx (k 0)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2)⁻¹ *
          (dotV (cx (k 0)) (cx (k 0)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2)⁻¹) *
        ((dotV (cx (k 1)) (cx (k 1)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2)⁻¹ *
          (dotV (cx (k 1)) (cx (k 1)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2)⁻¹)) := by
    have h0 : ∀ s, seCtDen2 s (cx (k 0)) (cx (k 1)) 0 = dotV (cx (k 0)) (cx (k 0)) :=
      fun s => add_zero _
    have h1 : ∀ s, seCtDen2 s (cx (k 0)) (cx (k 1)) 1 = dotV (cx (k 1)) (cx (k 1)) :=
      fun s => add_zero _
    have h2 := hE 2
    have h3 := hE 3
    have h4 := hE 4
    have h5 : seCtDen2 0 (cx (k 0)) (cx (k 1)) 2 = seCtDen2 s (cx (k 0)) (cx (k 1)) 2 := by
      fin_cases s <;> rfl
    have h6 : seCtDen2 0 (cx (k 0)) (cx (k 1)) 3 = seCtDen2 s (cx (k 0)) (cx (k 1)) 3 := by
      fin_cases s <;> rfl
    have h7 : seCtDen2 0 (cx (k 0)) (cx (k 1)) 4 ^ mxTwo s 4 =
        seCtDen2 s (cx (k 0)) (cx (k 1)) 4 ^ mxTwo s 4 := by
      fin_cases s <;> rfl
    have h8 : mxTwo s 0 = 1 ∧ mxTwo s 1 = 1 := by fin_cases s <;> exact ⟨rfl, rfl⟩
    simp only [den_twoS]
    rw [prod_lineE, Fin.prod_univ_five, h0, h1, h8.1, h8.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h5, h6, h7]
    field_simp
  rw [ProjLines.polyF, hP, linkTwoK, hph 0, hph 1]
  linear_combination (-I * (Q.e : ℂ) ^ 5 * ((2 * Real.pi) ^ 8 * (Q.m : ℂ) ^ 4)⁻¹ *
    (((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) / (Q.m : ℂ) ^ 4) ^ 2 *
      ∑ n, c n * seCtTarget2 s n (cx (k 0)) (cx (k 1))) * hL

/-- The parametric value of the two-loop classes of a skeleton with the target multipliers
`c / 48`. -/
noncomputable def twoPv (Q : Params) (s : Fin 2) (c : Fin 2 → ℂ) : ℂ :=
  pvL (twoS Q s).α (twoS Q s).q (twoS Q s).M (twoP Q s fun n => c n / 48)

/-- **The two-loop contour values are parametric integrals.** The gap, spanning and degree
conditions hold for `twoS Q s` and `twoP Q s c`. -/
theorem eq_pvL_two {Q : Params} {σ : ℝ} (hσ : Shift Q σ) (s : Fin 2)
    {R : (Fin 2 → Fin 4 → ℝ) → ℂ} {v : ℂ} (h : ContourValue (fun _ => σ) R v) (c : Fin 2 → ℂ)
    (hR : ∀ k, (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) →
      R k = linkTwoK Q (k 0) (k 1) * ∑ n, c n * seCtTarget2 s n (cx (k 0)) (cx (k 1))) :
    v = pvL (twoS Q s).α (twoS Q s).q (twoS Q s).M (twoP Q s c) := by
  have hm := hσ.hm
  refine h.eq_pvL_ae (fun i => ?_) ?_ (fun y hy => ?_) ?_
  · have h1 : ∀ M : ℝ, Q.m * σ < M → σ ^ 2 < (M / Q.m) ^ 2 := fun M hM => by
      have h2 := (lt_div_iff₀' hm).2 hM
      have h3 := hσ.pos
      nlinarith
    have h2 := h1 _ hσ.lt_mγ
    have h3 := h1 _ hσ.lt_Λ
    have h4 : (1 - σ) ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [hσ.pos, hσ.lt_one]
    have h5 : (1 - 2 * σ) ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [hσ.pos, hσ.lt_one]
    have h6 : restU 0 = 1 := rfl
    simp only [ProjLines.off, twoS, Fin.sum_univ_two]
    generalize lineE s i = t
    fin_cases t <;> simp only [Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
      Pi.zero_apply, h6]
    · convert h4 using 2; ring
    · convert h5 using 2; ring
    · convert h4 using 2; ring
    · convert h2 using 2; ring
    · convert h3 using 2; ring
    · convert h2 using 2; ring
    · convert h3 using 2; ring
  · have := totalDegree_twoP Q s c
    revert this
    fin_cases s <;> intro h <;> change _ ≤ _ at h <;> change _ < _
    · exact (Nat.add_le_add_right h _).trans_lt (by decide)
    · exact (Nat.add_le_add_right h _).trans_lt (by decide)
  · have h1 : ∃ i j, lineE s i = 0 ∧ lineE s j = 5 := by clear * -; revert s; decide
    obtain ⟨i, j, hi, hj⟩ := h1
    have h2 := hy i
    have h3 := hy j
    simp only [twoS, hi, hj, Fin.sum_univ_two] at h2 h3
    simp at h2 h3
    funext t
    fin_cases t
    · exact h2
    · exact h3
  · filter_upwards [ae_energy_ne_zero, ae_dotV_add_ne_zero hσ.pos.ne'] with ℓ h1 h2
    filter_upwards [eventually_dotV_ne_zero (fun _ => hσ.pos.ne') h1, h2] with a h3 h4 hD
    set k := realPt a (fun _ => σ) ℓ
    have hE : ∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0 := by
      have e : ∀ t : Fin 7, (∃ i, lineE s i = t) → ∃ i, lineE s i = t ∧
        (twoS Q s).den 0 0 0 (fun t => cx (k t)) i ≠ 0 := fun t ⟨i, hi⟩ => ⟨i, hi, hD i⟩
      simp only [den_twoS] at e
      obtain ⟨_, e1, e2⟩ := e 0 (by clear * -; revert s; decide)
      obtain ⟨_, e3, e4⟩ := e 1 (by clear * -; revert s; decide)
      rw [e1] at e2
      rw [e3] at e4
      have h5 : seCtDen2 s (cx (k 0)) (cx (k 1)) 4 ≠ 0 := by
        clear hR
        revert s
        refine Fin.forall_fin_two.2 ⟨fun _ e _ _ _ _ => ?_, fun _ _ _ _ _ _ => ?_⟩
        · obtain ⟨_, e5, e6⟩ := e 2 (by decide)
          rw [e5] at e6
          exact e6
        · change dotV (cx (k 0) + cx (k 1)) (cx (k 0) + cx (k 1)) + 0 ≠ 0
          rw [add_zero]
          have h6 : cx (k 0) + cx (k 1) = cx (k 0 + k 1) := funext fun μ => by simp [cx]
          rw [h6]
          exact h4
      intro i
      fin_cases i
      · change dotV (cx (k 0)) (cx (k 0)) + 0 ≠ 0
        rw [add_zero]
        exact h3 0
      · change dotV (cx (k 1)) (cx (k 1)) + 0 ≠ 0
        rw [add_zero]
        exact h3 1
      · fin_cases s <;> exact e2
      · fin_cases s <;> exact e4
      · exact h5
    rw [polyF_twoP hm.ne' s c k hE hD, hR k hE]

theorem PauliValue.tendsto_two {Q : Params} {σ : ℝ} (hσ : Shift Q σ) (s : Fin 2)
    {X : ℝ → SetEFixed.VertexFun} {G : (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (h : ∃ v, PauliValue (L := 2) Q.m X (fun _ => σ)
      (fun k => linkTwoK Q (k 0) (k 1) * G (cx (k 0)) (cx (k 1))) v) (c : Fin 2 → ℂ)
    (hG : ∀ k₁ k₂, (∀ i, seCtDen2 s k₁ k₂ i ≠ 0) →
      48 * G k₁ k₂ = ∑ n, c n * seCtTarget2 s n k₁ k₂) (e : ℝ) :
    Tendsto (CovFamily.pauliAtCanonical (EntryLim X) e Q.m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 8 * twoPv Q s c))) := by
  obtain ⟨v, hv⟩ := h
  rw [twoPv, ← eq_pvL_two hσ s hv.contour _ fun k hk => ?_]
  · exact hv.lim e
  · have h1 := hG _ _ hk
    simp only [Fin.sum_univ_two] at h1 ⊢
    linear_combination linkTwoK Q (k 0) (k 1) / 48 * h1

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F) (hM : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (e : ℝ)
include hM hmγ hΛ

/-- **The class `seTwoG`** of the skeleton `s`: a level-`0` `gaugeCt` (15 graphs). -/
theorem tendsto_twoG (s : Fin 2) : let Q := ctParamsLevel P Φ D 0
    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ =>
      ∑ j, ∑ v, valE P Φ D (seTwoG s j v) 0 ε p' p μ) e Q.m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 8 * twoPv Q s ![5 * (Q.δ₁ : ℂ), 0]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  refine PauliValue.tendsto_two hσ s (G := fun k₁ k₂ => ∑ j, ∑ v, seCtTwoG s j v Q.δ₁ k₁ k₂)
    (pauliValue_twoG P Φ D hmγ hΛ hσ s) _ (fun k₁ k₂ hk => ?_) e
  rw [seCtTwoG_sum s hk, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The class `seTwoF`** of the skeleton `s`: a level-`0` `fermionCt` (12 graphs). -/
theorem tendsto_twoF (s : Fin 2) : let Q := ctParamsLevel P Φ D 0
    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ =>
      ∑ j, ∑ l, valE P Φ D (seTwoF s j l) 0 ε p' p μ) e Q.m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 8 * twoPv Q s ![-4 * (Q.δ₂ : ℂ), Q.δm - Q.δ₂]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  refine PauliValue.tendsto_two hσ s (G := fun k₁ k₂ => ∑ j, ∑ l, seCtTwoF s j l Q.δ₂ Q.δm k₁ k₂)
    (pauliValue_twoF P Φ D hmγ hΛ hσ s) _ (fun k₁ k₂ hk => ?_) e
  rw [seCtTwoF_sum s hk, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

end Main

end QED.ChainProof.SetECtProj

end
