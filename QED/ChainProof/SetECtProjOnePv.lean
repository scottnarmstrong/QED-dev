/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjSum
public import QED.ThreeLoopE.SetECtNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The one-loop counterterm classes as parametric integrals

`oneS Q` is a list of six lines for the one-loop classes: the electron line `(r + k)² + 1`, four
times, and the photon lines `k² + (m_γ / m)²`, `k² + (Λ / m)²`. `oneP Q c` is a polynomial of degree
at most `6`, with

`oneP Q c / ∏ D = linkOneK Q k * ∑ₙ c n * seCtTarget1 n (-k)`.

`eq_pvL_one` proves every hypothesis of `ContourValue.eq_pvL` for this list and this polynomial.
Hence the limits at zero transfer of the canonical Pauli projections of the five one-loop classes are
`e⁻¹ m⁴ pvL …` (`tendsto_oneFF`, `tendsto_oneGF`, `tendsto_oneGG`, `tendsto_levelOneF`,
`tendsto_levelOneG`), for positive electron mass, photon mass and `Λ`, without other hypotheses.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.WickModel QED.TwoLoop.Enumeration
open QED.Algebra.DiracTrace (dotV)
open QED.Algebra.IBPCert
open QED.TwoLoop.Insertion (photonScalar)
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert
open QED.Integration.LoopParam (pvL)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtLine
open QED.ChainProof.SetEEnum
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.ChainProof.SetEFixed (EntryLim)

namespace QED.ChainProof.SetECtProj

/-! ### The targets -/

/-- `k²` times the target of `n` unit insertions, times `y ^ 4`, with `x = k²`, `u = 2 k⁰` and
`y = x - u` the electron denominator. -/
def oneNum {A : Type*} [CommRing A] (c : Fin 3 → A) (x u y : A) : A :=
  c 0 * (y * y * (-64 * (u * u) + 96 * y - 160 * x)) +
    c 1 * (y * (192 * (x * u) + 64 * (u * u) + 640 * x)) +
    c 2 * (128 * (y * (u * u)) - 192 * (y * y) + 1088 * (x * y) - 384 * y - 768 * (x * x) -
      1920 * x)

theorem target1_eq {k : Fin 4 → ℂ} (h : ∀ i, seCtDen1 k i ≠ 0) (c : Fin 3 → ℂ) :
    dotV k k * ∑ n, c n * seCtTarget1 n k =
      oneNum c (dotV k k) (dotV k k - seCtDen1 k 1) (seCtDen1 k 1) / seCtDen1 k 1 ^ 4 := by
  have h0 : seCtDen1 k 0 = dotV k k := rfl
  have hx := h 0
  have hy := h 1
  rw [← h0]
  simp only [Fin.sum_univ_three, seCtTarget1]
  simp [f1aV0pTarget, f1aV0pTarget_0, f1aV1pTarget, f1aV1pTarget_0, f1aV2pTarget, f1aV2pTarget_0,
    ctF1aV0Rem, ctF1aV1Rem, ctF1aV2Rem, LinComb.eval, Poly.eval, seCtEvalKira, Fin.prod_univ_two]
  generalize seCtDen1 k 1 = y at *
  generalize seCtDen1 k 0 = x at *
  unfold oneNum
  field_simp
  ring

/-! ### The line list -/

/-- The six lines, in units of the mass. -/
noncomputable def oneS (Q : Params) : ProjLines 1 (Fin 6) where
  row _ _ := 1
  q := ![restU, restU, restU, restU, 0, 0]
  c := 0
  M := ![1, 1, 1, 1, Q.mγ / Q.m, Q.Λ / Q.m]

/-- `k²` as a polynomial. -/
noncomputable def oneX : MvPolynomial (Fin 1 × Fin 4) ℂ :=
  -(.X (0, 0) * .X (0, 0)) + (.X (0, 1) * .X (0, 1) + (.X (0, 2) * .X (0, 2) +
    .X (0, 3) * .X (0, 3)))

/-- `2 k⁰` as a polynomial. -/
noncomputable def oneU : MvPolynomial (Fin 1 × Fin 4) ℂ := 2 * .X (0, 0)

/-- The numerator. -/
noncomputable def oneP (Q : Params) (c : Fin 3 → ℂ) : MvPolynomial (Fin 1 × Fin 4) ℂ :=
  .C ((Q.e : ℂ) ^ 3 * ((2 * Real.pi) ^ 4 * (Q.m : ℂ) ^ 2)⁻¹ *
      (((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) / (Q.m : ℂ) ^ 4)) *
    oneNum (fun n => .C (c n)) oneX oneU (oneX - oneU)

theorem oneX_eval (k : Fin 1 → Fin 4 → ℂ) :
    MvPolynomial.eval (fun j => k j.1 j.2) oneX = dotV (k 0) (k 0) := by
  simp only [oneX, map_add, map_neg, map_mul, MvPolynomial.eval_X, ProjLines.dotV_self,
    Fin.sum_univ_three]
  change _ = -(k 0 0) ^ 2 + (k 0 1 ^ 2 + k 0 2 ^ 2 + k 0 3 ^ 2)
  ring

theorem totalDegree_oneP (Q : Params) (c : Fin 3 → ℂ) : (oneP Q c).totalDegree ≤ 6 := by
  have mul : ∀ {p q : MvPolynomial (Fin 1 × Fin 4) ℂ} {a b n : ℕ}, p.totalDegree ≤ a →
      q.totalDegree ≤ b → a + b ≤ n → (p * q).totalDegree ≤ n := fun hp hq h =>
    (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hp hq).trans h)
  have add : ∀ {p q : MvPolynomial (Fin 1 × Fin 4) ℂ} {n : ℕ}, p.totalDegree ≤ n →
      q.totalDegree ≤ n → (p + q).totalDegree ≤ n := fun hp hq =>
    (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
  have sub : ∀ {p q : MvPolynomial (Fin 1 × Fin 4) ℂ} {n : ℕ}, p.totalDegree ≤ n →
      q.totalDegree ≤ n → (p - q).totalDegree ≤ n := fun hp hq =>
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hp hq)
  have hC : ∀ a : ℂ, (MvPolynomial.C a : MvPolynomial (Fin 1 × Fin 4) ℂ).totalDegree ≤ 0 :=
    fun a => (MvPolynomial.totalDegree_C a).le
  have hn : ∀ (n : ℕ) [n.AtLeastTwo],
      (OfNat.ofNat n : MvPolynomial (Fin 1 × Fin 4) ℂ).totalDegree ≤ 0 := fun n _ => by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin 1 × Fin 4) (R := ℂ)) n]; exact hC _
  have hX : ∀ j, (MvPolynomial.X j : MvPolynomial (Fin 1 × Fin 4) ℂ).totalDegree ≤ 1 :=
    fun j => (MvPolynomial.totalDegree_X j).le
  have hXX := fun j => mul (n := 2) (hX j) (hX j) le_rfl
  have hx : oneX.totalDegree ≤ 2 :=
    add ((MvPolynomial.totalDegree_neg _).trans_le (hXX _)) (add (hXX _) (add (hXX _) (hXX _)))
  have hu : oneU.totalDegree ≤ 1 := mul (hn 2) (hX _) le_rfl
  have hy : (oneX - oneU).totalDegree ≤ 2 := sub hx (hu.trans one_le_two)
  have hn' : (-64 : MvPolynomial (Fin 1 × Fin 4) ℂ).totalDegree ≤ 0 :=
    (MvPolynomial.totalDegree_neg _).trans_le (hn 64)
  have huu := mul (n := 2) hu hu le_rfl
  have hyy := mul (n := 4) hy hy le_rfl
  refine mul (hC _) (b := 6) (add (add ?_ ?_) ?_) le_rfl
  · exact mul (hC _) (mul hyy (sub (add (mul hn' huu le_rfl) (mul (hn 96) hy le_rfl))
      (mul (hn 160) hx le_rfl)) le_rfl) le_rfl
  · exact mul (hC _) (mul hy (add (add (mul (hn 192) (mul (n := 4) hx hu (by norm_num)) le_rfl)
      (mul (hn 64) huu (by norm_num))) (mul (hn 640) hx (by norm_num))) le_rfl) le_rfl
  · exact mul (hC _) (sub (sub (sub (add (sub
      (mul (hn 128) (mul (n := 6) hy huu (by norm_num)) le_rfl)
      (mul (hn 192) hyy (by norm_num)))
      (mul (hn 1088) (mul (n := 4) hx hy le_rfl) (by norm_num))) (mul (hn 384) hy (by norm_num)))
      (mul (hn 768) (mul (n := 4) hx hx le_rfl) (by norm_num))) (mul (hn 1920) hx (by norm_num)))
      le_rfl

/-- The denominators of the line list at a real momentum. -/
theorem den_oneS (Q : Params) (k : Fin 1 → Fin 4 → ℝ) (i : Fin 6) :
    (oneS Q).den 0 0 0 (fun s => cx (k s)) i =
      ![seCtDen1 (cx (-k 0)) 1, seCtDen1 (cx (-k 0)) 1, seCtDen1 (cx (-k 0)) 1,
        seCtDen1 (cx (-k 0)) 1, dotV (cx (k 0)) (cx (k 0)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2,
        dotV (cx (k 0)) (cx (k 0)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2] i := by
  have h1 : seCtDen1 (cx (-k 0)) 1 = dotV (cx (restU + k 0)) (cx (restU + k 0)) + 1 := by
    rw [← cx_neg_mom]; rfl
  have h2 : (oneS Q).qx 0 0 (fun s => cx (k s)) i = cx ((oneS Q).q i + k 0) := by
    funext μ
    simp [ProjLines.qx, oneS, cx, add_comm]
  rw [h1, ProjLines.den, h2]
  fin_cases i <;> simp [oneS]

/-- **The polynomial represents the integrand.** -/
theorem polyF_oneP {Q : Params} (hm : Q.m ≠ 0) (c : Fin 3 → ℂ) (k : Fin 1 → Fin 4 → ℝ)
    (hk : dotV (cx (k 0)) (cx (k 0)) ≠ 0)
    (hD : ∀ i, (oneS Q).den 0 0 0 (fun s => cx (k s)) i ≠ 0) :
    (oneS Q).polyF (oneP Q c) (fun s => cx (k s)) =
      linkOneK Q (k 0) * ∑ n, c n * seCtTarget1 n (cx (-k 0)) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have h1 := hD 0
  have h2 := hD 4
  have h3 := hD 5
  rw [den_oneS] at h1 h2 h3
  have hu : dotV (cx (k 0)) (cx (k 0)) - 2 * cx (k 0) 0 = seCtDen1 (cx (-k 0)) 1 := by
    change _ = dotV (_ - _) (_ - _) + 1
    rw [cx_neg_mom]
    simp only [ProjLines.dotV_self, cx, restU, Pi.add_apply, Fin.sum_univ_three]
    simp
    ring
  have h4 := target1_eq (k := cx (-k 0)) (Fin.forall_fin_two.2 ⟨by
    change dotV _ _ ≠ 0; rwa [dotV_cx_neg], h1⟩) c
  rw [dotV_cx_neg] at h4
  have hph : photonScalar Q.mγ Q.Λ 0 (Q.m • k 0) = ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) /
      (Q.m : ℂ) ^ 4 * ((dotV (cx (k 0)) (cx (k 0)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2)⁻¹ *
        (dotV (cx (k 0)) (cx (k 0)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2)⁻¹) := by
    have e : ((Minkowski.dot (Q.m • k 0) (Q.m • k 0) : ℝ) : ℂ) =
        (Q.m : ℂ) ^ 2 * dotV (cx (k 0)) (cx (k 0)) := by
      simp only [Minkowski.dot, dotV, cx, Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∀ M : ℝ, (((Minkowski.dot (Q.m • k 0) (Q.m • k 0) + M ^ 2 : ℝ) : ℂ) -
        ((0 : ℝ) : ℂ) * I) = (Q.m : ℂ) ^ 2 *
          (dotV (cx (k 0)) (cx (k 0)) + ((M / Q.m : ℝ) : ℂ) ^ 2) := fun M => by
      rw [ofReal_add, e]
      push_cast
      field_simp
      ring
    change _ + _ ≠ (0 : ℂ) at h2 h3
    rw [photonScalar, e2, e2]
    rw [mul_inv, mul_inv, ← mul_sub, inv_sub_inv h2 h3, div_eq_mul_inv, mul_inv]
    push_cast
    field_simp
    ring
  have h5 : MvPolynomial.eval (fun j : Fin 1 × Fin 4 => cx (k j.1) j.2) (oneP Q c) =
      (Q.e : ℂ) ^ 3 * ((2 * Real.pi) ^ 4 * (Q.m : ℂ) ^ 2)⁻¹ *
        (((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) / (Q.m : ℂ) ^ 4) *
      oneNum c (dotV (cx (k 0)) (cx (k 0)))
        (dotV (cx (k 0)) (cx (k 0)) - seCtDen1 (cx (-k 0)) 1) (seCtDen1 (cx (-k 0)) 1) := by
    have hX := oneX_eval fun s => cx (k s)
    have hU : MvPolynomial.eval (fun j : Fin 1 × Fin 4 => cx (k j.1) j.2) oneU =
        dotV (cx (k 0)) (cx (k 0)) - seCtDen1 (cx (-k 0)) 1 := by
      rw [← hu]
      simp [oneU]
    simp only [oneP, oneNum, map_mul, map_add, map_sub, map_neg, map_ofNat, MvPolynomial.eval_C,
      hX, hU, sub_sub_cancel]
  have h6 : ∏ i, ((oneS Q).den 0 0 0 (fun s => cx (k s)) i)⁻¹ = (seCtDen1 (cx (-k 0)) 1 ^ 4)⁻¹ *
      ((dotV (cx (k 0)) (cx (k 0)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2)⁻¹ *
        (dotV (cx (k 0)) (cx (k 0)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2)⁻¹) := by
    simp only [den_oneS, Fin.prod_univ_six]
    change _⁻¹ * _⁻¹ * _⁻¹ * _⁻¹ * (_ + _)⁻¹ * (_ + _)⁻¹ = _
    rw [← inv_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine (congrArg₂ (· * ·) h5 h6).trans ?_
  rw [linkOneK, linkPhot, hph]
  rw [div_eq_mul_inv] at h4
  linear_combination (-(Q.e : ℂ) ^ 3 * ((2 * Real.pi) ^ 4 * (Q.m : ℂ) ^ 2)⁻¹ *
        (((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) / (Q.m : ℂ) ^ 4) *
        ((dotV (cx (k 0)) (cx (k 0)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2)⁻¹ *
        (dotV (cx (k 0)) (cx (k 0)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2)⁻¹)) * h4

/-- **The one-loop contour values are parametric integrals.** All the hypotheses of
`ContourValue.eq_pvL` hold for `oneS Q` and `oneP Q c`. -/
theorem eq_pvL_one {Q : Params} {σ : ℝ} (hσ : Shift Q σ) {R : (Fin 1 → Fin 4 → ℝ) → ℂ} {v : ℂ}
    (h : ContourValue (fun _ => -σ) R v) (c : Fin 3 → ℂ)
    (hR : ∀ k, (∀ i, seCtDen1 (cx (-k 0)) i ≠ 0) →
      R k = linkOneK Q (k 0) * ∑ n, c n * seCtTarget1 n (cx (-k 0))) :
    v = pvL (oneS Q).α (oneS Q).q (oneS Q).M (oneP Q c) := by
  have hm := hσ.hm
  refine h.eq_pvL (fun _ => neg_ne_zero.2 hσ.pos.ne') (fun i => ?_) ?_ (fun y hy => ?_)
    fun k hk hD => ?_
  · have h1 : ∀ M : ℝ, Q.m * σ < M → (-σ) ^ 2 < (M / Q.m) ^ 2 := fun M hM => by
      have h2 := (lt_div_iff₀' hm).2 hM
      have h3 := hσ.pos
      nlinarith
    have h2 := h1 _ hσ.lt_mγ
    have h3 := h1 _ hσ.lt_Λ
    have h4 : (-σ + 1) ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [hσ.pos, hσ.lt_one]
    have h5 : (oneS Q).off (fun _ => -σ) i = -σ + (oneS Q).q i 0 := by
      simp [ProjLines.off, oneS]
    rw [h5]
    have h6 : (-σ + restU 0) ^ 2 < (1 : ℝ) ^ 2 := h4
    fin_cases i
    iterate 4 exact h6
    · exact (add_zero (-σ)).symm ▸ h2
    · exact (add_zero (-σ)).symm ▸ h3
  · have := totalDegree_oneP Q c
    omega
  · funext s
    obtain rfl := Subsingleton.elim s 0
    simpa [oneS] using hy 0
  · rw [polyF_oneP hm.ne' c k (hk 0) hD]
    have h1 := hD 0
    rw [den_oneS] at h1
    exact (hR k (Fin.forall_fin_two.2 ⟨by change dotV _ _ ≠ 0; rw [dotV_cx_neg]; exact hk 0,
      h1⟩)).symm

/-- An admissible shift exists for positive masses. -/
theorem exists_shift {Q : Params} (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) :
    ∃ σ, Shift Q σ := by
  obtain ⟨σ, h0, h1⟩ := exists_between (lt_min one_pos (lt_min (div_pos hmγ hm) (div_pos hΛ hm)))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h1
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
  exact ⟨σ, hm, h0, h1, (lt_div_iff₀' hm).1 h2, (lt_div_iff₀' hm).1 h3⟩

/-! ### The five one-loop classes -/

/-- The parametric value of the one-loop classes with the target multipliers `c / 48`. -/
noncomputable def onePv (Q : Params) (c : Fin 3 → ℂ) : ℂ :=
  pvL (oneS Q).α (oneS Q).q (oneS Q).M (oneP Q fun n => c n / 48)

theorem PauliValue.tendsto_one {Q : Params} {σ : ℝ} (hσ : Shift Q σ) {X : ℝ → SetEFixed.VertexFun}
    {G : (Fin 4 → ℂ) → ℂ}
    (h : ∃ v, PauliValue (L := 1) Q.m X (fun _ => -σ) (fun k => linkOneK Q (k 0) * G (cx (-k 0))) v)
    (c : Fin 3 → ℂ)
    (hG : ∀ k, (∀ i, seCtDen1 k i ≠ 0) → 48 * G k = ∑ n, c n * seCtTarget1 n k) (e : ℝ) :
    Tendsto (CovFamily.pauliAtCanonical (EntryLim X) e Q.m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 4 * onePv Q c))) := by
  obtain ⟨v, hv⟩ := h
  rw [onePv, ← eq_pvL_one hσ hv.contour _ fun k hk => ?_]
  · exact hv.lim e
  · have h1 := hG _ hk
    have h2 : ∑ n, c n / 48 * seCtTarget1 n (cx (-k 0)) =
        (∑ n, c n * seCtTarget1 n (cx (-k 0))) / 48 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [h2, ← h1]
    ring

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F) (hM : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (e : ℝ)
include hM hmγ hΛ

/-- **The class `seOneFF`**: two level-`0` `fermionCt`. -/
theorem tendsto_oneFF : let Q := ctParamsLevel P Φ D 0
    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ =>
      ∑ r, valE P Φ D (seOneFF r) 0 ε p' p μ) e Q.m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 4 * onePv Q ![3 * (Q.δ₂ : ℂ) ^ 2,
        -(3 * Q.δ₂ * (Q.δm - Q.δ₂)), (Q.δm - Q.δ₂ : ℂ) ^ 2]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  refine PauliValue.tendsto_one hσ (G := fun k => ∑ r, seCtOneFF r Q.δ₂ Q.δm k)
    (pauliValue_oneFF P Φ D hmγ hΛ hσ) _ (fun k hk => ?_) e
  rw [seCtOneFF_sum hk, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **The class `seOneGF`**: a `gaugeCt` and a `fermionCt` of level `0`. -/
theorem tendsto_oneGF : let Q := ctParamsLevel P Φ D 0
    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ =>
      ∑ v, ∑ l, valE P Φ D (seOneGF v l) 0 ε p' p μ) e Q.m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 4 * onePv Q ![-6 * (Q.δ₁ : ℂ) * Q.δ₂,
        3 * Q.δ₁ * (Q.δm - Q.δ₂), 0]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  refine PauliValue.tendsto_one hσ (G := fun k => ∑ v, ∑ l, seCtOneGF v l Q.δ₁ Q.δ₂ Q.δm k)
    (pauliValue_oneGF P Φ D hmγ hΛ hσ) _ (fun k hk => ?_) e
  rw [seCtOneGF_sum hk, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **The class `seOneGG`**: two level-`0` `gaugeCt`. -/
theorem tendsto_oneGG : let Q := ctParamsLevel P Φ D 0
    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ =>
      ∑ v, valE P Φ D (seOneGG v) 0 ε p' p μ) e Q.m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 4 * onePv Q ![3 * (Q.δ₁ : ℂ) ^ 2, 0, 0]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  refine PauliValue.tendsto_one hσ (G := fun k => ∑ v, seCtOneGG v Q.δ₁ k)
    (pauliValue_oneGG P Φ D hmγ hΛ hσ) _ (fun k hk => ?_) e
  rw [seCtOneGG_sum hk, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **`repS1`, `repS0`**: a level-`1` `fermionCt`. -/
theorem tendsto_levelOneF : let Q := ctParamsLevel P Φ D 1
    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ =>
      ∑ l, valE P Φ D (oneF l) 1 ε p' p μ) e Q.m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 4 * onePv Q ![-2 * (Q.δ₂ : ℂ), Q.δm - Q.δ₂, 0]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  refine PauliValue.tendsto_one hσ (G := fun k => ∑ l, seCtOneF l Q.δ₂ Q.δm k)
    (pauliValue_levelOneF P Φ D hmγ hΛ hσ) _ (fun k hk => ?_) e
  rw [seCtOneF_sum hk, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **`repS4`, `repS3`, `repS2`**: a level-`1` `gaugeCt`. -/
theorem tendsto_levelOneG : let Q := ctParamsLevel P Φ D 1
    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ =>
      ∑ v, valE P Φ D (oneG v) 1 ε p' p μ) e Q.m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 4 * onePv Q ![3 * (Q.δ₁ : ℂ), 0, 0]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  refine PauliValue.tendsto_one hσ (G := fun k => ∑ v, seCtOneG v Q.δ₁ k)
    (pauliValue_levelOneG P Φ D hmγ hΛ hσ) _ (fun k hk => ?_) e
  rw [seCtOneG_sum hk, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end Main

end QED.ChainProof.SetECtProj

end
