/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.IntervalRows
public import QED.FourLoop.ProperTime.Layout
public import QED.DimReg.GaussSplitZero
public import QED.DimReg.GaussSub
public import QED.DimReg.NumExps
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Hosts: the Gaussian integrals of the words

A `Host` is a Gaussian integral over the momenta of the photons with the lines of a word, at
`p² = -1` and electron mass `1`. The integral over the parameters of the electron lines converges at
fixed photon parameters (`Host.integrableOn_fibre`), and the integral of the result over the photon
parameters has the value `polyVal` that is used in the reduction of the integrals
(`Host.hasVal_projected`).
-/

@[expose] public section

open QED.DimReg QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.F3cJet
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.ProperTime (dimBand)
open Matrix MeasureTheory Set
open scoped BigOperators

namespace QED.FourLoop.GroupV

noncomputable section

/-- **A host**: a Gaussian integral over loop momenta with photon lines and electron lines, and the
powers of its lines. It has all lines that occur in the reduction of its integrals; the lines of the
word itself are chosen by `keep`. -/
structure Host where
  /-- The number of loops, one for each photon. -/
  L : ℕ
  /-- The number of quadratic forms. -/
  K : ℕ
  /-- The number of lines. -/
  N : ℕ
  /-- The number of electron lines with a parameter. -/
  q : ℕ
  /-- The quadratic forms: those of the lines, and more for the numerators. -/
  E : GaussForm L K
  /-- The forms that belong to the lines. -/
  H : Fin N ↪ Fin K
  /-- The lines with a parameter: the photons first, then the electron lines. -/
  keep : Fin (L + q) ↪ Fin N
  /-- The momenta of the lines. -/
  u : Fin N → Fin (L + 1) → ℝ
  shape : HasIntervalRows u
  loop : ∀ i, LineCone.loopPart u i ≠ 0
  sym : ∀ h, (E.B h).IsSymm
  line : ∀ i, E.B (H i) = Matrix.vecMulVec (u i) (u i)
  mass : ∀ i, E.m (H i) = u i (Fin.last L) ^ 2
  photon : ∀ i : Fin L, u (keep (Fin.castAdd q i)) = Pi.single i.castSucc 1
  electron : ∀ i : Fin q, u (keep (Fin.natAdd L i)) (Fin.last L) = 1
  /-- The powers of the lines. -/
  ν : Fin K → ℤ
  pos : ∀ i, 1 ≤ ν (H (keep i))
  off : ∀ b ∉ range (keep.trans H), ν b = 0

namespace Host

variable (h : Host)

/-- The forms of the lines with a parameter. -/
def active := h.keep.trans h.H

/-- The powers of the lines for the numerator `X ^ α`: each factor lowers one power. -/
def label (α : Fin h.K →₀ ℕ) (b : Fin h.K) : ℤ := h.ν b - (α b : ℤ)

/-- The integrand of the numerator `X ^ α` at photon parameters `t` and electron parameters `u`, in
dimension `d` and at `p² = -1`. -/
def fibre (d : ℝ) (α : Fin h.K →₀ ℕ) (t : Fin h.L → ℝ) (u : Fin h.q → ℝ) :=
  h.E.dens h.active d (-1) (h.label α) (fun b => α b) (Fin.append t u)

/-- **The integral with the numerator `P` at fixed photon parameters**, over the parameters of the
electron lines. -/
def projected (d : ℝ) (P : MvPolynomial (Fin h.K) ℝ) (t : Fin h.L → ℝ) : ℂ :=
  ∑ α ∈ P.support, (P.coeff α : ℂ) * ∫ u in orth (Fin h.q), h.fibre d α t u

end Host

/-- The active photon rows form the identity matrix on the loop coordinates. -/
private theorem active_photon_matrix (h : Host) :
    (Matrix.of fun i : Fin h.L => LineCone.loopPart (h.u ∘ h.keep) (Fin.castAdd h.q i)) = 1 := by
  ext i j
  simp [LineCone.loopPart, h.photon, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The active photon rows give a basis for the loop momenta. -/
private theorem active_base (h : Host) :
    ∃ b, LineCone.IsBase (LineCone.loopPart (h.u ∘ h.keep)) b := by
  refine ⟨Fin.castAdd h.q, ?_⟩
  rw [LineCone.IsBase, active_photon_matrix h, Matrix.det_one]
  exact one_ne_zero

/-- The host masses put the denominator rows on shell. -/
private theorem host_onShell (h : Host) :
    LineCone.OnShell h.u (fun i => h.E.m (h.H i)) :=
  ⟨h.loop, fun i => Or.inr (h.mass i)⟩

/-- The active lines have on-shell masses and carry loop momentum. -/
private theorem active_onShell (h : Host) :
    LineCone.OnShell (h.u ∘ h.keep) (fun i => h.E.m (h.active i)) :=
  (host_onShell h).comp h.keep

/-- Each active quadratic is the square of its line row. -/
private theorem active_line (h : Host) (i : Fin (h.L + h.q)) :
    h.E.B (h.active i) = vecMulVec (h.u (h.keep i)) (h.u (h.keep i)) :=
  h.line (h.keep i)

/-- The full and active line lists span all loop momenta. -/
theorem Host.valued (h : Host) {d : ℝ} (hd : Irr (d : ℂ)) :
    h.E.Valued h.H d (-1) ∧ h.E.Lines h.H (-1) ∧ h.E.Lines h.active (-1) := by
  have hbase : ∃ b, LineCone.IsBase (LineCone.loopPart h.u) b := by
    obtain ⟨b, hb⟩ := active_base h
    exact ⟨h.keep ∘ b, hb⟩
  have hs : LineCone.Signs h.u (fun i => h.E.m (h.H i)) := by
    simpa only [h.mass] using h.shape.signs
  exact ⟨(host_onShell h).valued hd hs h.sym h.line hbase,
    (host_onShell h).lines h.sym h.line hbase (-1),
    (active_onShell h).lines h.sym (active_line h) (active_base h) (-1)⟩

/-- The monomial orders restore the original labels on the active lines. -/
private theorem label_lift (h : Host) (α : Fin h.K →₀ ℕ) :
    GaussForm.Lift h.active (h.label α) (fun b => α b) := by
  constructor
  · intro i
    simpa [Host.label, Host.active] using h.pos i
  · intro b hb
    simp [Host.label, h.off b hb]

/-- Deleting inactive lines preserves the value of every monomial label. -/
theorem Host.isVal_active (h : Host) {d : ℝ} (α : Fin h.K →₀ ℕ) (hd : 0 < d)
    (hi : Irr (d : ℂ)) : GaussForm.Lift h.active (h.label α) (fun b => α b) ∧
      h.E.IsVal h.active d (-1) (h.label α) (h.E.val h.H d (-1) (h.label α)) := by
  obtain ⟨hv, hl, hg⟩ := h.valued hi
  have hr : range h.active ⊆ range h.H := by
    rintro _ ⟨i, rfl⟩
    exact ⟨h.keep i, rfl⟩
  have hn : GaussForm.Off h.active (h.label α) := by
    intro b hb
    simp [Host.label, h.off b hb]
  exact ⟨label_lift h α, (hv.val_sub hd hl hg hr hn).2⟩

/-- Keeping the photon tuple in the Gram determinant gives a uniform lower bound. -/
private theorem fibre_det_lower (h : Host) (t : Fin h.L → ℝ) (u : Fin h.q → ℝ)
    (ht : t ∈ orth (Fin h.L)) (hu : u ∈ orth (Fin h.q)) :
    (∏ i, t i) / h.L.factorial ≤
      MvPolynomial.eval (mellinZeroExtend h.active (Fin.append t u)) h.E.polyU := by
  classical
  have hn : (0 : ℝ) < h.L.factorial := by positivity
  rw [GaussForm.eval_polyU, GaussForm.loopBlock_Q_extend (active_line h),
    div_le_iff₀ hn, mul_comm, LineCone.factorial_mul_det]
  have hx (i : Fin (h.L + h.q)) : 0 < Fin.append t u i := by
    cases i using Fin.addCases with
    | left i => simpa using mem_orth.1 ht i
    | right i => simpa using mem_orth.1 hu i
  refine le_trans ?_ (Finset.single_le_sum (f := fun b : Fin h.L → Fin (h.L + h.q) =>
    (∏ k, Fin.append t u (b k)) *
      (Matrix.of fun k => LineCone.loopPart (h.u ∘ h.keep) (b k)).det ^ 2)
      (fun b _ => mul_nonneg (Finset.prod_nonneg fun k _ => (hx (b k)).le) (sq_nonneg _))
      (Finset.mem_univ (Fin.castAdd h.q)))
  rw [active_photon_matrix h, Matrix.det_one, one_pow, mul_one]
  simp

/-- Testing a positive semidefinite quadratic form at a given vector bounds its inverse form. -/
private theorem inverse_quad_lower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hdet : A.det ≠ 0) (c z : Fin n → ℝ) :
    2 * (z ⬝ᵥ c) - z ⬝ᵥ (A *ᵥ z) ≤ c ⬝ᵥ (A⁻¹ *ᵥ c) := by
  have hz : A *ᵥ (A⁻¹ *ᵥ c) = c := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, one_mulVec]
  have hc := hA.isHermitian.star_dotProduct_mulVec_comm (A⁻¹ *ᵥ c) z
  simp only [star_trivial, hz] at hc
  have hn := hA.dotProduct_mulVec_nonneg (A⁻¹ *ᵥ c - z)
  simp only [star_trivial, mulVec_sub, hz, sub_dotProduct, dotProduct_sub, hc] at hn
  rw [dotProduct_comm (A⁻¹ *ᵥ c) c] at hn
  linarith

/-- A nonzero binary row has dot product between `δ` and `1` with the constant test vector. -/
private theorem binary_row_dot {L : ℕ} (w : Fin L → ℝ)
    (hb : ∀ i, w i = 0 ∨ w i = 1) (hw : w ≠ 0) :
    let δ : ℝ := 1 / (L + 1)
    δ ≤ w ⬝ᵥ (fun _ => δ) ∧ w ⬝ᵥ (fun _ => δ) ≤ 1 := by
  intro δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! H
    exact hw (funext H)
  have hn (i : Fin L) : 0 ≤ w i := by rcases hb i with e | e <;> simp [e]
  have hle (i : Fin L) : w i ≤ 1 := by rcases hb i with e | e <;> simp [e]
  have hs : 1 ≤ ∑ i, w i := by
    rw [← (hb i).resolve_left hi]
    exact Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)
  have hs' : ∑ i, w i ≤ L := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  have hz : w ⬝ᵥ (fun _ => δ) = (∑ i, w i) * δ := by simp [dotProduct, Finset.sum_mul]
  rw [hz]
  refine ⟨by simpa using mul_le_mul_of_nonneg_right hs hδ.le, ?_⟩
  exact (mul_le_mul_of_nonneg_right hs' hδ.le).trans (by dsimp [δ]; field_simp; linarith)

/-- A test vector with all loop entries equal gives exponential decay in every electron time. -/
private theorem fibre_expo_bound (h : Host) (t : Fin h.L → ℝ) (u : Fin h.q → ℝ)
    (ht : t ∈ orth (Fin h.L)) (hu : u ∈ orth (Fin h.q)) :
    h.E.expo (-1) (mellinZeroExtend h.active (Fin.append t u)) ≤
      Real.exp ((1 / (h.L + 1) : ℝ) ^ 2 * ∑ i, t i) *
        Real.exp (-(1 / (h.L + 1) : ℝ) * ∑ j, u j) := by
  classical
  let x := Fin.append t u
  let y := mellinZeroExtend h.active x
  let Q := h.E.Q y
  let A := loopBlock Q
  let c : Fin h.L → ℝ := fun i => Q i.castSucc (Fin.last h.L)
  let δ : ℝ := 1 / (h.L + 1)
  let z : Fin h.L → ℝ := fun _ => δ
  let v := LineCone.loopPart (h.u ∘ h.keep)
  let a : Fin (h.L + h.q) → ℝ := fun i => h.u (h.keep i) (Fin.last h.L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hx (i : Fin (h.L + h.q)) : 0 < x i := by
    cases i using Fin.addCases with
    | left i => simpa [x] using mem_orth.1 ht i
    | right i => simpa [x] using mem_orth.1 hu i
  have hA : A = ∑ i, x i • vecMulVec (v i) (v i) :=
    GaussForm.loopBlock_Q_extend (active_line h) x
  have hQ : Q = ∑ i, x i • vecMulVec (h.u (h.keep i)) (h.u (h.keep i)) := by
    simp only [Q, y, GaussForm.Q_extend, active_line]
  have hc : c = ∑ i, (x i * a i) • v i := by
    funext j
    simp only [c, hQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      Finset.sum_apply, Pi.smul_apply, a, v, LineCone.loopPart, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hmass : (∑ b, y b * h.E.m b) = Q (Fin.last h.L) (Fin.last h.L) := by
    rw [hQ, show y = mellinZeroExtend h.active x from rfl, GaussForm.sum_extend_mul]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show h.E.m (h.active i) = a i ^ 2 from h.mass (h.keep i), pow_two]
  have hdet : 0 < MvPolynomial.eval y h.E.polyU :=
    (div_pos (Finset.prod_pos fun i _ => mem_orth.1 ht i) (by positivity)).trans_le
      (fibre_det_lower h t u ht hu)
  have hdetA : A.det ≠ 0 := by rw [← GaussForm.eval_polyU]; exact hdet.ne'
  have hpsd : A.PosSemidef := by
    rw [hA]
    refine posSemidef_sum _ fun i _ => PosSemidef.smul ?_ (hx i).le
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i)
  have htest : 2 * (z ⬝ᵥ c) - z ⬝ᵥ (A *ᵥ z) =
      ∑ i, x i * (2 * a i * (v i ⬝ᵥ z) - (v i ⬝ᵥ z) ^ 2) := by
    rw [hc, hA, Matrix.sum_mulVec]
    simp only [smul_mulVec, vecMulVec_mulVec, dotProduct_sum, dotProduct_smul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm z (v i)]
    change _ - x i * ((v i ⬝ᵥ z) * (v i ⬝ᵥ z)) = _
    ring
  have hz_photon (i : Fin h.L) : v (Fin.castAdd h.q i) ⬝ᵥ z = δ := by
    have hv : v (Fin.castAdd h.q i) = Pi.single i 1 := by
      funext j
      simp [v, LineCone.loopPart, h.photon, Pi.single_apply]
    rw [hv]
    simp [dotProduct, Pi.single_apply, z]
  have a_photon (i : Fin h.L) : a (Fin.castAdd h.q i) = 0 := by
    change h.u (h.keep (Fin.castAdd h.q i)) (Fin.last h.L) = 0
    rw [h.photon]
    simp
  have hlower : δ * (∑ j, u j) - δ ^ 2 * (∑ i, t i) ≤
      2 * (z ⬝ᵥ c) - z ⬝ᵥ (A *ᵥ z) := by
    rw [htest, Fin.sum_univ_add]
    simp only [x, Fin.append_left, Fin.append_right, a_photon, hz_photon, a, h.electron]
    have he : δ * (∑ j, u j) ≤ ∑ j, u j *
        (2 * 1 * (v (Fin.natAdd h.L j) ⬝ᵥ z) - (v (Fin.natAdd h.L j) ⬝ᵥ z) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm δ]
      refine mul_le_mul_of_nonneg_left ?_ (mem_orth.1 hu j).le
      obtain ⟨hlo, hhi⟩ := binary_row_dot (v (Fin.natAdd h.L j))
        (fun _ => h.shape.1 _ _) (h.loop (h.keep (Fin.natAdd h.L j)))
      change δ ≤ v (Fin.natAdd h.L j) ⬝ᵥ z at hlo
      change v (Fin.natAdd h.L j) ⬝ᵥ z ≤ 1 at hhi
      have hh := mul_nonneg (hδ.le.trans hlo) (sub_nonneg.mpr hhi)
      nlinarith
    have hp : ∑ i, t i * (2 * 0 * δ - δ ^ 2) = -(δ ^ 2 * ∑ i, t i) := by
      simp only [mul_zero, zero_mul, zero_sub, mul_neg, Finset.sum_neg_distrib]
      rw [← Finset.sum_mul, mul_comm]
    rw [hp]
    linarith
  have hsv : MvPolynomial.eval y h.E.polyV / MvPolynomial.eval y h.E.polyU = schur Q := by
    rw [GaussForm.eval_polyV, GaussForm.eval_polyU, ←
      det_loopBlock_mul_schur (GaussForm.isSymm_Q h.sym y) hdetA, mul_div_cancel_left₀ _ hdetA]
  change h.E.expo (-1) y ≤ _
  rw [GaussForm.expo, hsv, hmass, schur, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -Q (Fin.last h.L) (Fin.last h.L) - -1 *
    (Q (Fin.last h.L) (Fin.last h.L) - c ⬝ᵥ (A⁻¹ *ᵥ c)) ≤
    δ ^ 2 * (∑ i, t i) + -δ * ∑ j, u j
  linarith [hlower.trans (inverse_quad_lower hpsd hdetA c z)]

/-- An orthant monomial remains integrable with exponential damping in each coordinate. -/
private theorem integrable_monomial_exp {q : ℕ} (k : Fin q → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun u : Fin q → ℝ => (∏ j, u j ^ k j) * Real.exp (-δ * ∑ j, u j))
      (orth (Fin q)) := by
  have h1 (j : Fin q) : IntegrableOn (fun r : ℝ => r ^ k j * Real.exp (-δ * r)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k j : ℝ))
        (by have := Nat.cast_nonneg (α := ℝ) (k j); linarith) one_pos hδ)
  unfold IntegrableOn orth
  rw [volume_pi, Measure.restrict_pi_pi]
  simp only [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod h1

/-- The restricted polynomial terms of the Gaussian derivatives are fibre-integrable. -/
private theorem fibre_term_integrable (h : Host) (t : Fin h.L → ℝ) (ht : t ∈ orth (Fin h.L))
    (k : Fin (h.L + h.q) → ℕ) (r : ℝ) (hr : r ≤ 0) (p : MvPolynomial (Fin h.K) ℝ) :
    IntegrableOn (fun u : Fin h.q → ℝ =>
      (∏ i, Fin.append t u i ^ k i) *
        (MvPolynomial.eval (mellinZeroExtend h.active (Fin.append t u)) p *
          MvPolynomial.eval (mellinZeroExtend h.active (Fin.append t u)) h.E.polyU ^ r *
            h.E.expo (-1) (mellinZeroExtend h.active (Fin.append t u)))) (orth (Fin h.q)) := by
  classical
  let δ : ℝ := 1 / (h.L + 1)
  let m : ℝ := (∏ i, t i) / h.L.factorial
  let y : (Fin h.q → ℝ) → Fin h.K → ℝ := fun u => mellinZeroExtend h.active (Fin.append t u)
  let f : (Fin h.q → ℝ) → ℝ := fun u =>
    MvPolynomial.eval (y u) h.E.polyU ^ r * h.E.expo (-1) (y u)
  have hy : Measurable y := by
    apply (measurable_mellinZeroExtend h.active).comp
    refine Measurable.of_eval fun i => ?_
    cases i using Fin.addCases with
    | left i => simp
    | right i => simpa using measurable_pi_apply (X := fun _ : Fin h.q => ℝ) i
  have hEval (p : MvPolynomial (Fin h.K) ℝ) :
      Measurable (fun u => MvPolynomial.eval (y u) p) :=
    (MvPolynomial.continuous_eval p).measurable.comp hy
  have hf : Measurable f := by
    dsimp [f, GaussForm.expo]
    fun_prop (disch := apply hEval)
  have hm : 0 < m := div_pos (Finset.prod_pos fun i _ => mem_orth.1 ht i) (by positivity)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hf_nonneg (u : Fin h.q → ℝ) (hu : u ∈ orth (Fin h.q)) : 0 ≤ f u := by
    have hU := hm.trans_le (fibre_det_lower h t u ht hu)
    exact mul_nonneg (Real.rpow_nonneg hU.le _) (Real.exp_pos _).le
  have hf_bound (u : Fin h.q → ℝ) (hu : u ∈ orth (Fin h.q)) :
      f u ≤ (m ^ r * Real.exp (δ ^ 2 * ∑ i, t i)) * Real.exp (-δ * ∑ j, u j) := by
    have hU := fibre_det_lower h t u ht hu
    dsimp [f]
    rw [mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hm hU hr)
      (fibre_expo_bound h t u ht hu) (Real.exp_pos _).le (Real.rpow_nonneg hm.le _)
  have hint (n : Fin h.q → ℕ) :
      IntegrableOn (fun u : Fin h.q → ℝ => (∏ j, u j ^ n j) * f u) (orth (Fin h.q)) := by
    apply ((integrable_monomial_exp n hδ).const_mul
      (m ^ r * Real.exp (δ ^ 2 * ∑ i, t i))).mono'
    · exact (show Measurable (fun u : Fin h.q → ℝ => (∏ j, u j ^ n j) * f u) by
        fun_prop).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_orth).mono fun u hu => ?_
      have hp : 0 ≤ ∏ j, u j ^ n j :=
        Finset.prod_nonneg fun j _ => pow_nonneg (mem_orth.1 hu j).le _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (hf_nonneg u hu))]
      simpa only [mul_left_comm _ (∏ j, u j ^ n j)] using
        mul_le_mul_of_nonneg_left (hf_bound u hu) hp
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    refine (h₁.add h₂).congr_fun (fun u _ => ?_) measurableSet_orth
    simp only [Pi.add_apply, map_add]
    ring
  | monomial β c =>
    by_cases hb : ∀ b ∉ range h.active, β b = 0
    · let n : Fin (h.L + h.q) → ℕ := fun i => k i + β (h.active i)
      refine IntegrableOn.congr_fun ((hint (fun j => n (Fin.natAdd h.L j))).const_mul
        (c * ∏ i, t i ^ n (Fin.castAdd h.q i))) (fun u _ => ?_) measurableSet_orth
      have he : MvPolynomial.eval (y u) (MvPolynomial.monomial β c) =
          c * ∏ i, Fin.append t u i ^ β (h.active i) := by
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          prod_pow_mellinZeroExtend, ite_eq_left hb]
      rw [show mellinZeroExtend h.active (Fin.append t u) = y u from rfl, he]
      have hp : (∏ i, Fin.append t u i ^ k i) * (∏ i, Fin.append t u i ^ β (h.active i)) =
          (∏ i : Fin h.L, t i ^ n (Fin.castAdd h.q i)) *
            ∏ j : Fin h.q, u j ^ n (Fin.natAdd h.L j) := by
        rw [← Finset.prod_mul_distrib]
        simp only [← pow_add]
        change (∏ i, Fin.append t u i ^ n i) = _
        simp [Fin.prod_univ_add]
      dsimp only [f]
      linear_combination -(c * (MvPolynomial.eval (y u) h.E.polyU ^ r *
        h.E.expo (-1) (y u))) * hp
    · refine (integrableOn_zero (ε' := ℝ)).congr_fun (fun u _ => ?_) measurableSet_orth
      have he : MvPolynomial.eval (y u) (MvPolynomial.monomial β c) = 0 := by
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          prod_pow_mellinZeroExtend, ite_eq_right hb, mul_zero]
      simp [show mellinZeroExtend h.active (Fin.append t u) = y u from rfl, he]

/-- With the photon times fixed, every lifted monomial density is integrable over electron times. -/
theorem Host.integrableOn_fibre (h : Host) {d : ℝ} (hd : d ∈ dimBand) (α : Fin h.K →₀ ℕ)
    {t : Fin h.L → ℝ} (ht : t ∈ orth (Fin h.L)) :
    IntegrableOn (h.fibre d α t) (orth (Fin h.q)) := by
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  let p : Fin (h.L + h.q) → ℤ := fun i => h.label α (h.active i) + (α (h.active i) : ℤ)
  let k : Fin (h.L + h.q) → ℕ := fun i => (p i - 1).toNat
  let y : (Fin h.q → ℝ) → Fin h.K → ℝ := fun u => mellinZeroExtend h.active (Fin.append t u)
  have hk (i : Fin (h.L + h.q)) : (k i : ℤ) = p i - 1 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr ((label_lift h α).one_le i))
  obtain ⟨l, hl, -⟩ := h.E.exists_rep d (-1) h.sym (fun b => α b)
  have hint : IntegrableOn (fun u : Fin h.q → ℝ =>
      (∏ i, Fin.append t u i ^ k i) * h.E.rep d (-1) l (y u)) (orth (Fin h.q)) := by
    clear hl
    induction l with
    | nil => simp [GaussForm.rep]
    | cons a l ih =>
      have hr : -(d / 2) - (a.2 : ℝ) ≤ 0 := by
        have := Nat.cast_nonneg (α := ℝ) a.2
        linarith
      refine ((fibre_term_integrable h t ht k _ hr a.1).add ih).congr_fun
        (fun u _ => ?_) measurableSet_orth
      simp only [Pi.add_apply, GaussForm.rep, List.map_cons, List.sum_cons, y]
      ring
  refine IntegrableOn.congr_fun (hint.ofReal.const_mul (∏ i, (Complex.Gamma (p i))⁻¹))
    (fun u hu => ?_) measurableSet_orth
  have hU : 0 < MvPolynomial.eval (y u) h.E.polyU :=
    (div_pos (Finset.prod_pos fun i _ => mem_orth.1 ht i) (by positivity)).trans_le
      (fibre_det_lower h t u ht hu)
  have hp (i : Fin (h.L + h.q)) :
      ((Fin.append t u i : ℝ) : ℂ) ^ (p i - 1) = ((Fin.append t u i ^ k i : ℝ) : ℂ) := by
    rw [← hk, zpow_natCast, Complex.ofReal_pow]
  unfold Host.fibre GaussForm.dens
  rw [hl _ hU, Finset.prod_mul_distrib]
  change (∏ i, (Complex.Gamma (p i))⁻¹) *
    Complex.ofReal ((∏ i, Fin.append t u i ^ k i) * h.E.rep d (-1) l (y u)) = _
  rw [Complex.ofReal_mul, Complex.ofReal_prod]
  have hΓ (i : Fin (h.L + h.q)) :
      (h.label α (h.active i) : ℂ) + (α (h.active i) : ℂ) = (p i : ℂ) := by simp [p]
  simp only [hΓ, ← hp]
  ring

/-- Partial integration preserves the value of a monomial density. -/
private theorem fibre_hasVal (h : Host) {d : ℝ} (hd : d ∈ dimBand)
    (hi : Irr (d : ℂ)) (α : Fin h.K →₀ ℕ) :
    HasVal (fun t => ∫ u in orth (Fin h.q), h.fibre d α t u)
      (h.E.val h.H d (-1) (h.label α)) := by
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  obtain ⟨hl, hv⟩ := h.isVal_active α hd0 hi
  let e : Fin (h.L + h.q) ≃ Fin h.L ⊕ Fin h.q := finSumFinEquiv.symm
  have he (t : Fin h.L → ℝ) (u : Fin h.q → ℝ) :
      Sum.elim t u ∘ e = Fin.append t u := by
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [e]
  have hp := (hv _ hl).comp_equiv e
  exact hp.proj (fun t ht => by
    simp only [he]
    exact (h.integrableOn_fibre hd α ht : IntegrableOn (h.fibre d α t) _)) |>.congr
    (fun t _ => by simp [he, Host.fibre])

/-- **The value of a host with a numerator** is the integral over the photon parameters of its
values
at fixed photon parameters, in the sense of `HasVal`. -/
theorem Host.hasVal_projected (h : Host) {d : ℝ} (hd : d ∈ dimBand) (hi : Irr (d : ℂ))
    (P : MvPolynomial (Fin h.K) ℝ) :
    HasVal (h.projected d P) (h.E.polyVal h.H d (-1) h.ν P) := by
  unfold Host.projected GaussForm.polyVal
  exact HasVal.finset_sum P.support fun α _ =>
    HasVal.const_mul _ (fibre_hasVal h hd hi α)

end

end QED.FourLoop.GroupV

end
