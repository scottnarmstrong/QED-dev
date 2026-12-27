/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopUnitsB
public import QED.FourLoop.SetFour.InnerEpsFlow

/-!
# The projection at rest of the graphs of group IV(b)

* `hostKer_chordB`, `hostKer_massB`: the integrand of a graph at complex loop momenta and every
  prescription, in Euclidean components;
* `linkProj_chordB`, `linkProj_massB`: its projection at rest at real Euclidean loop momenta, in
  units of the mass of the loop, is `lineProj`: the photons times `electronLine` contracted with
  `softRing`, and the loop at zero momentum transfer times a factor which does not depend on the
  graph nor on the inner momenta;
* `sum_linkProj_chordB`, `sum_linkProj_massB`: the sums over the graphs, with `chordRing` and
  `massRing`.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl
open QED.TotalProof.Lbl.Word (phase)
open QED.WickModel (Params)
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Linear)
open QED.ChainPilot.Marked (Rule)
open QED.ChainProof.RepsIntBB (cv epC phC denC)
open QED.ChainProof.SetECtNumLink (linkProj)
open QED.ChainProof.SetECtProj (shiftPt)
open QED.FourLoop.InnerLight (toE realE propAt photonAt sqC sqC_toE propAt_toE)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

variable {l : ℕ}

/-! ### The kernels in Euclidean components -/

theorem momC_eq_formE (p' p : Fin 4 → ℝ) (w : Fin l → Fin 4 → ℂ) (k : Linear l) :
    momC p' p w k = formE (cv p') (cv p) w k := by
  funext ν
  simp only [momC, formE_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, cv]

theorem epC_momC (M ε : ℝ) (p' p : Fin 4 → ℝ) (w : Fin l → Fin 4 → ℂ) (k : Linear l) :
    epC M ε (momC p' p w k) =
      propAt M (massAt M ε) (formE (realE p') (realE p) (fun j => toE (w j)) k) := by
  rw [← propAt_toE, momC_eq_formE, toE_formE]
  rfl

theorem phC_momC (μ₀ Λ ε : ℝ) (p' p : Fin 4 → ℝ) (w : Fin l → Fin 4 → ℂ) (k : Linear l)
    (i j : Fin 4) : phC μ₀ Λ ε (momC p' p w k) i j = (Minkowski.metric i j : ℂ) *
      photonAt μ₀ Λ ε (sqC (formE (realE p') (realE p) (fun j => toE (w j)) k)) := by
  have h : formE (realE p') (realE p) (fun j => toE (w j)) k = toE (momC p' p w k) := by
    rw [momC_eq_formE, toE_formE]
    rfl
  rw [h, sqC_toE, phC, photonAt, denC, denC]
  push_cast
  simp only [add_sub_assoc]

/-- The integrand of any graph in Euclidean components, before the sum over the indices. -/
theorem hostKer_word {m c w : ℕ} (line : Fin (m + 1) → Rule (w + w))
    (loop : Fin (c + 1) → Rule (w + w)) (probe : Fin (m + 1) ⊕ Fin (c + 1))
    (k : Fin w → Linear l) (q : Fin l) (X : Params) (M ε : ℝ) (z : Fin l → Fin 4 → ℂ)
    (p' p : Fin 4 → ℝ) (μ α β : Fin 4) :
    hostKer (wordHost line loop probe k q) X M ε z p' p μ α β =
      Mixed.norm l * ∑ d : Fin (w + w) → Id,
        lineProd m (fun j => siteK X.e μ d (line j))
          (fun j => (1 / I) • propAt X.m (massAt X.m ε) (formE (realE p') (realE p)
            (fun j => toE (z j)) ((wordHost line loop probe k q).electron j))) α β *
        (ringProd (fun j => siteK X.e μ d (loop j))
          fun j => (1 / I) • propAt M (massAt M ε) (formE (realE p') (realE p)
            (fun j => toE (z j)) ((wordHost line loop probe k q).ring j))).trace *
        ∏ j, (1 / I) * ((Minkowski.metric (d (j.castAdd w)) (d (j.natAdd w)) : ℂ) *
          photonAt X.mγ X.Λ ε (sqC (formE (realE p') (realE p) (fun j => toE (z j)) (k j)))) := by
  simp only [hostKer, epC_momC, phC_momC, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    tipIndex, Sum.elim_inl]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_comm (lineProd _ _ _ _ _), mul_right_comm]

/-- **The integrand of a graph with an inner photon**, at complex loop momenta. -/
theorem hostKer_chordB (X : Params) (M ε : ℝ) (w : Fin 4 → Fin 4 → ℂ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) (i : Fin 6) (c : Fin 10) :
    hostKer (chordB i c) X M ε w p' p μ = (Mixed.norm 4 * (I * X.e ^ 9) * phase μ) •
      ∑ a : Fin 3 → Fin 4, (photonAt X.mγ X.Λ ε (sqC (toE (w 3))) *
        lightE X.mγ X.Λ ε (realE p' - realE p) (toE (w 0)) (toE (w 0) + toE (w 1)) *
          ∑ ν, ringE (chordB i c) M (massAt M ε) (realE p' - realE p) (fun j => toE (w j))
            (endsFour a ν) μ) •
        openE X.m (massAt X.m ε) (realE p') (toE (w 0)) (toE (w 0) + toE (w 1)) a := by
  ext α β
  have h := sum_chordB X.e X.m M X.mγ X.Λ ε (massAt X.m ε) (massAt M ε) (realE p') (realE p)
    (fun j => toE (w j)) μ α β i c
  rw [hostKer_word, h]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- **The integrand of a graph with a mass insertion**, at complex loop momenta. -/
theorem hostKer_massB (X : Params) (M ε : ℝ) (w : Fin 3 → Fin 4 → ℂ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) (i : Fin 6) (v : Fin 4) :
    hostKer (massB i v) X M ε w p' p μ = (Mixed.norm 3 * (I * X.e ^ 7) * phase μ) •
      ∑ a : Fin 3 → Fin 4,
        (lightE X.mγ X.Λ ε (realE p' - realE p) (toE (w 0)) (toE (w 0) + toE (w 1)) *
          ringE (massB i v) M (massAt M ε) (realE p' - realE p) (fun j => toE (w j))
            (Fin.append a a) μ) •
        openE X.m (massAt X.m ε) (realE p') (toE (w 0)) (toE (w 0) + toE (w 1)) a := by
  ext α β
  have h := sum_massB X.e X.m M X.mγ X.Λ ε (massAt X.m ε) (massAt M ε) (realE p') (realE p)
    (fun j => toE (w j)) μ α β i v
  rw [hostKer_word, h]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### The projection -/

/-- The projection of the three photons, of the open line and of a loop with the value `R₀` at zero
momentum transfer and the derivative `R'`. -/
noncomputable def lineProj (y μ Λ : ℝ) (k₁ k₃ : E4) (R₀ : (Fin 3 → Fin 4) → Fin 4 → ℂ)
    (R' : SoftTensor) : ℂ :=
  1 / (48 * y) * (photonsE μ Λ k₁ k₃ * ∑ a, ∑ u, ∑ ρ, electronLine y k₁ k₃ a u ρ * R' a u ρ) +
    ∑ a, ∑ u, R₀ a u * openProj y μ Λ k₁ k₃ a u

theorem toE_shift (x : Fin l → E4) (j : Fin l) : toE (shiftPt I 0 x j) = castE (x j) := by
  funext μ
  refine Fin.cases ?_ (fun k => ?_) μ
  · simp only [toE, shiftPt, castE, Fin.cons_zero, Pi.zero_apply, ofReal_zero, add_zero]
    linear_combination (-(x j 0 : ℂ)) * I_mul_I
  · simp only [toE, shiftPt, castE, Fin.cons_succ]

theorem toE_shift_scale (M : ℝ) (x : Fin l → E4) (j : Fin l) :
    toE (shiftPt I 0 (M • x) j) = (M : ℂ) • castE (x j) := by
  rw [toE_shift, Pi.smul_apply, castE_scale]

/-- **The projection at rest of a graph with an inner photon.** -/
theorem linkProj_chordB {X : Params} {M : ℝ} (hM : 0 < M) (hm : 0 < X.m) (hμ : 0 < X.mγ)
    (hΛ : 0 < X.Λ) {x : Fin 4 → E4} (h₁ : x 0 ≠ 0) (h₃ : x 0 + x 1 ≠ 0) (i : Fin 6)
    (c : Fin 10) :
    linkProj X.m (hostKer (chordB i c) X M 0 (shiftPt I 0 (M • x))) =
      Mixed.norm 4 * (I * X.e ^ 9) * ((M : ℂ) ^ 16)⁻¹ *
        (photonE (X.mγ / M) (X.Λ / M) (sqE (x 3)) *
          lineProj (X.m / M) (X.mγ / M) (X.Λ / M) (x 0) (x 0 + x 1)
            (fun a u => ∑ ν, restRing (chordB i c) x (endsFour a ν) u)
            fun a u ρ => ∑ ν, softRing (chordB i c) x (endsFour a ν) u ρ) := by
  have hM' : M ≠ 0 := hM.ne'
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM'
  have em : X.m = M * (X.m / M) := by field_simp
  have eμ : X.mγ = M * (X.mγ / M) := by field_simp
  have eΛ : X.Λ = M * (X.Λ / M) := by field_simp
  have ea : castE (x 0) + castE (x 1) = castE (x 0 + x 1) := by funext μ; simp [castE]
  set C : ℂ := Mixed.norm 4 * (I * X.e ^ 9) * ((M : ℂ) ^ 16)⁻¹ *
    photonE (X.mγ / M) (X.Λ / M) (sqE (x 3))
  let R (a : Fin 3 → Fin 4) (u : Fin 4) (Δ : Fin 4 → ℂ) : ℂ :=
    C * ∑ ν, ringE (chordB i c) 1 (massAt 1 0) Δ (fun j => castE (x j)) (endsFour a ν) u
  have key : (fun p' p => hostKer (chordB i c) X M 0 (shiftPt I 0 (M • x)) (M • p') (M • p)) =
      fun p' p u => phase u • ∑ a, R a u (realE p' - realE p) •
        lightE (X.mγ / M) (X.Λ / M) 0 (realE p' - realE p) (castE (x 0)) (castE (x 0 + x 1)) •
          openE (X.m / M) (massAt (X.m / M) 0) (realE p') (castE (x 0)) (castE (x 0 + x 1)) a := by
    funext p' p u
    have e1 (a : Fin 3 → Fin 4) (ν : Fin 4) := ringE_scale hM' (chordB i c) (realE p' - realE p)
      (fun j => castE (x j)) (endsFour a ν) u
    have e2 := photonAt_scale M (X.mγ / M) (X.Λ / M) (castE (x 3))
    have e3 := lightE_scale M (X.mγ / M) (X.Λ / M) (realE p' - realE p) (castE (x 0))
      (castE (x 0 + x 1))
    have e4 (a : Fin 3 → Fin 4) := openE_scale hM' (X.m / M) (realE p') (castE (x 0))
      (castE (x 0 + x 1)) a
    rw [← eμ, ← eΛ] at e2 e3
    simp only [← em] at e4
    rw [hostKer_chordB]
    simp only [toE_shift_scale, realE_scale, ← smul_sub, ← smul_add, ea, e2, e3, e4]
    simp only [e1, photonAt_castE, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    simp only [R, C, ← Finset.mul_sum]
    change _ * (_ * _ * (((M : ℂ) ^ (5 + 1))⁻¹ * _) * _) = _
    field_simp
    ring
  rw [show linkProj X.m = linkProj (M * (X.m / M)) by rw [← em], linkProj_scale hM', key]
  refine (linkProj_openE (div_pos hm hM) (div_pos hμ hM) (div_pos hΛ hM) h₁ h₃
    (R' := fun a u ρ => C * ∑ ν, softRing (chordB i c) x (endsFour a ν) u ρ) fun a u ρ =>
      (HasDerivAt.fun_sum fun ν _ => hasDerivAt_ringE (chordB i c) x (endsFour a ν) u ρ).const_mul
        C).trans ?_
  have e0 (a : Fin 3 → Fin 4) (u : Fin 4) : R a u 0 =
      C * ∑ ν, restRing (chordB i c) x (endsFour a ν) u := by
    simp only [R]
    exact congrArg (C * ·) (Finset.sum_congr rfl fun ν _ => ringE_zero _ _ _ _)
  simp only [e0, mul_left_comm _ C, mul_assoc C, ← Finset.mul_sum]
  rw [← mul_add, lineProj]
  simp only [C, mul_assoc]

/-- **The projection at rest of a graph with a mass insertion.** -/
theorem linkProj_massB {X : Params} {M : ℝ} (hM : 0 < M) (hm : 0 < X.m) (hμ : 0 < X.mγ)
    (hΛ : 0 < X.Λ) {x : Fin 3 → E4} (h₁ : x 0 ≠ 0) (h₃ : x 0 + x 1 ≠ 0) (i : Fin 6)
    (v : Fin 4) :
    linkProj X.m (hostKer (massB i v) X M 0 (shiftPt I 0 (M • x))) =
      Mixed.norm 3 * (I * X.e ^ 7) * ((M : ℂ) ^ 13)⁻¹ *
        lineProj (X.m / M) (X.mγ / M) (X.Λ / M) (x 0) (x 0 + x 1)
          (fun a u => restRing (massB i v) x (Fin.append a a) u)
          fun a u ρ => softRing (massB i v) x (Fin.append a a) u ρ := by
  have hM' : M ≠ 0 := hM.ne'
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM'
  have em : X.m = M * (X.m / M) := by field_simp
  have eμ : X.mγ = M * (X.mγ / M) := by field_simp
  have eΛ : X.Λ = M * (X.Λ / M) := by field_simp
  have ea : castE (x 0) + castE (x 1) = castE (x 0 + x 1) := by funext μ; simp [castE]
  set C : ℂ := Mixed.norm 3 * (I * X.e ^ 7) * ((M : ℂ) ^ 13)⁻¹
  let R (a : Fin 3 → Fin 4) (u : Fin 4) (Δ : Fin 4 → ℂ) : ℂ :=
    C * ringE (massB i v) 1 (massAt 1 0) Δ (fun j => castE (x j)) (Fin.append a a) u
  have key : (fun p' p => hostKer (massB i v) X M 0 (shiftPt I 0 (M • x)) (M • p') (M • p)) =
      fun p' p u => phase u • ∑ a, R a u (realE p' - realE p) •
        lightE (X.mγ / M) (X.Λ / M) 0 (realE p' - realE p) (castE (x 0)) (castE (x 0 + x 1)) •
          openE (X.m / M) (massAt (X.m / M) 0) (realE p') (castE (x 0)) (castE (x 0 + x 1)) a := by
    funext p' p u
    have e1 (a : Fin 3 → Fin 4) := ringE_scale hM' (massB i v) (realE p' - realE p)
      (fun j => castE (x j)) (Fin.append a a) u
    have e3 := lightE_scale M (X.mγ / M) (X.Λ / M) (realE p' - realE p) (castE (x 0))
      (castE (x 0 + x 1))
    have e4 (a : Fin 3 → Fin 4) := openE_scale hM' (X.m / M) (realE p') (castE (x 0))
      (castE (x 0 + x 1)) a
    rw [← eμ, ← eΛ] at e3
    simp only [← em] at e4
    rw [hostKer_massB]
    simp only [toE_shift_scale, realE_scale, ← smul_sub, ← smul_add, ea, e3, e4]
    simp only [e1, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    simp only [R, C]
    change _ * (_ * (((M : ℂ) ^ (4 + 1))⁻¹ * _) * _) = _
    field_simp
    ring
  rw [show linkProj X.m = linkProj (M * (X.m / M)) by rw [← em], linkProj_scale hM', key]
  refine (linkProj_openE (div_pos hm hM) (div_pos hμ hM) (div_pos hΛ hM) h₁ h₃
    (R' := fun a u ρ => C * softRing (massB i v) x (Fin.append a a) u ρ) fun a u ρ =>
      (hasDerivAt_ringE (massB i v) x (Fin.append a a) u ρ).const_mul C).trans ?_
  have e0 (a : Fin 3 → Fin 4) (u : Fin 4) : R a u 0 =
      C * restRing (massB i v) x (Fin.append a a) u := congrArg (C * ·) (ringE_zero _ _ _ _)
  simp only [e0, mul_left_comm _ C, mul_assoc C, ← Finset.mul_sum]
  rw [← mul_add, lineProj]

/-! ### The sums over the graphs -/

theorem sum_lineProj {κ : Type*} (S : Finset κ) (y μ Λ : ℝ) (k₁ k₃ : E4)
    (R₀ : κ → (Fin 3 → Fin 4) → Fin 4 → ℂ) (R' : κ → SoftTensor) :
    ∑ s ∈ S, lineProj y μ Λ k₁ k₃ (R₀ s) (R' s) =
      lineProj y μ Λ k₁ k₃ (fun a u => ∑ s ∈ S, R₀ s a u) fun a u ρ => ∑ s ∈ S, R' s a u ρ := by
  simp only [lineProj, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]

/-- **The projection at rest of the 60 graphs with an inner photon.** -/
theorem sum_linkProj_chordB {X : Params} {M : ℝ} (hM : 0 < M) (hm : 0 < X.m) (hμ : 0 < X.mγ)
    (hΛ : 0 < X.Λ) {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) (L l : E4) :
    ∑ i, ∑ c, linkProj X.m
        (hostKer (chordB i c) X M 0 (shiftPt I 0 (M • ![k₁, k₃ - k₁, L, l]))) =
      Mixed.norm 4 * (I * X.e ^ 9) * ((M : ℂ) ^ 16)⁻¹ *
        (photonE (X.mγ / M) (X.Λ / M) (sqE l) *
          lineProj (X.m / M) (X.mγ / M) (X.Λ / M) k₁ k₃
            (fun a u => ∑ i : Fin 6, ∑ c : Fin 10, ∑ ν,
              restRing (chordB i c) ![k₁, k₃ - k₁, L, l] (endsFour a ν) u)
            (chordRing k₁ k₃ L l)) := by
  have h (i : Fin 6) (c : Fin 10) := linkProj_chordB hM hm hμ hΛ
    (x := (![k₁, k₃ - k₁, L, l] : Fin 4 → E4)) h₁ (by simpa using h₃) i c
  have e : (![k₁, k₃ - k₁, L, l] : Fin 4 → E4) 0 + (![k₁, k₃ - k₁, L, l] : Fin 4 → E4) 1 = k₃ :=
    add_sub_cancel k₁ k₃
  simp only [h, e, ← Finset.mul_sum]
  congr 2
  change ∑ i, ∑ c, lineProj _ _ _ k₁ k₃ _ _ = _
  simp only [sum_lineProj]
  rfl

/-- **The projection at rest of the 24 graphs with a mass insertion.** -/
theorem sum_linkProj_massB {X : Params} {M : ℝ} (hM : 0 < M) (hm : 0 < X.m) (hμ : 0 < X.mγ)
    (hΛ : 0 < X.Λ) {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) (L : E4) :
    ∑ i, ∑ v, linkProj X.m
        (hostKer (massB i v) X M 0 (shiftPt I 0 (M • ![k₁, k₃ - k₁, L]))) =
      Mixed.norm 3 * (I * X.e ^ 7) * ((M : ℂ) ^ 13)⁻¹ *
        lineProj (X.m / M) (X.mγ / M) (X.Λ / M) k₁ k₃
          (fun a u => ∑ i : Fin 6, ∑ v : Fin 4,
            restRing (massB i v) ![k₁, k₃ - k₁, L] (Fin.append a a) u)
          (massRing k₁ k₃ L) := by
  have h (i : Fin 6) (v : Fin 4) := linkProj_massB hM hm hμ hΛ
    (x := (![k₁, k₃ - k₁, L] : Fin 3 → E4)) h₁ (by simpa using h₃) i v
  have e : (![k₁, k₃ - k₁, L] : Fin 3 → E4) 0 + (![k₁, k₃ - k₁, L] : Fin 3 → E4) 1 = k₃ :=
    add_sub_cancel k₁ k₃
  simp only [h, e, ← Finset.mul_sum]
  congr 1
  change ∑ i, ∑ v, lineProj _ _ _ k₁ k₃ _ _ = _
  simp only [sum_lineProj]
  rfl

end QED.FourLoop.LoopB

end
