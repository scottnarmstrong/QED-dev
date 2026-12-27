/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenWord
public import QED.FourLoop.SetFour.OpenSlope
public import QED.FourLoop.SetFour.GraphMoved
public import QED.FourLoop.SetFour.LoopLineB

/-!
# The projection at rest of the graphs of group IV(c)

The unit is the mass of the electron. The momenta `k₁`, `k₃` of the photons move with `r` times the
momentum transfer.

* `hostKer_chordC`, `hostKer_plain`, `hostKer_massC`: the integrands at complex loop momenta;
* `unitKer`: a loop which depends only on the transfer, the three photons and an open line;
* `linkProj_unitKer`: its projection at rest is `mixE`, a term with the derivative on the loop and
  a term with the loop at zero transfer;
* `movedKer_chordC`, `movedKer_plain`, `movedKer_massC`: the integrands of the graphs are of this
  form.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl
open QED.TotalProof.Lbl.Word (phase)
open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetECtNumLink (axis linkProj)
open QED.ChainProof.SetECtProj (shiftPt)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.FourLoop.InnerLight (toE realE realHom propAt photonAt sqC)
open QED.FourLoop.Ring
open QED.FourLoop.LoopB (SoftTensor lightE lightE_zero lightE_scale massAt openE openE_scale
  photonsE hostKer_word toE_shift_scale realE_scale realE_axis realE_restMomentum propAt_scale
  photonAt_scale photonAt_castE den_restE electronDen_ne den_photon differentiableAt_photonAt
  differentiableAt_propAt differentiableAt_smul_entry linkProj_transfer linkProj_scale)
open QED.FourLoop.LoopC (fourE threeE fourSoft fourSlope hasDerivAt_fourE_moved castE_smul
  castE_sub)

namespace QED.FourLoop.OpenPhoton

/-! ### The integrands at complex loop momenta -/

/-- **The integrand of a graph with the additional photon**, at complex loop momenta. -/
theorem hostKer_chordC (X : Params) (M ε : ℝ) (w : Fin 4 → Fin 4 → ℂ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) (i : Fin 6) (c : Fin 8) :
    hostKer (chordC i c) X M ε w p' p μ = (Mixed.norm 4 * (I * X.e ^ 9) * phase μ) •
      ∑ a : Fin 3 → Fin 4, (photonAt X.mγ X.Λ ε (sqC (toE (w 3))) *
        lightE X.mγ X.Λ ε (realE p' - realE p) (toE (w 0)) (toE (w 0) + toE (w 1)) *
          fourE i M (massAt M ε) (realE p' - realE p) (toE (w 0)) (toE (w 0) + toE (w 1))
            (toE (w 2)) a μ) •
        chordE X.m (massAt X.m ε) (segE (realE p') (realE p) (toE (w 0)) (toE (w 0) + toE (w 1)))
          (toE (w 3)) (placeC c) a := by
  ext α β
  have h := sum_chordC X.e X.m M X.mγ X.Λ ε (massAt X.m ε) (massAt M ε) (realE p') (realE p)
    (fun j => toE (w j)) μ α β i c
  rw [← chordC_rule i c] at h
  refine (hostKer_word ..).trans ((congrArg _ h).trans ?_)
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **The integrand of the graph without additional photon**, at complex loop momenta. -/
theorem hostKer_plain (X : Params) (M ε : ℝ) (w : Fin 3 → Fin 4 → ℂ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) (i : Fin 6) :
    hostKer (plain i) X M ε w p' p μ = (Mixed.norm 3 * (-(X.e : ℂ) ^ 7) * phase μ) •
      ∑ a : Fin 3 → Fin 4,
        (1 * lightE X.mγ X.Λ ε (realE p' - realE p) (toE (w 0)) (toE (w 0) + toE (w 1)) *
          fourE i M (massAt M ε) (realE p' - realE p) (toE (w 0)) (toE (w 0) + toE (w 1))
            (toE (w 2)) a μ) •
        plainE X.m (massAt X.m ε) (segE (realE p') (realE p) (toE (w 0)) (toE (w 0) + toE (w 1)))
          a := by
  ext α β
  have h := sum_plain X.e X.m M X.mγ X.Λ ε (massAt X.m ε) (massAt M ε) (realE p') (realE p)
    (fun j => toE (w j)) μ α β i
  refine (hostKer_word ..).trans ((congrArg _ h).trans ?_)
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **The integrand of a graph with a mass insertion**, at complex loop momenta. -/
theorem hostKer_massC (X : Params) (M ε : ℝ) (w : Fin 3 → Fin 4 → ℂ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) (i : Fin 6) (v : Fin 2) :
    hostKer (massC i v) X M ε w p' p μ = (Mixed.norm 3 * (I * X.e ^ 7) * phase μ) •
      ∑ a : Fin 3 → Fin 4,
        (1 * lightE X.mγ X.Λ ε (realE p' - realE p) (toE (w 0)) (toE (w 0) + toE (w 1)) *
          fourE i M (massAt M ε) (realE p' - realE p) (toE (w 0)) (toE (w 0) + toE (w 1))
            (toE (w 2)) a μ) •
        massE X.m (massAt X.m ε) (segE (realE p') (realE p) (toE (w 0)) (toE (w 0) + toE (w 1)))
          (segM v) a := by
  ext α β
  have h := sum_massC X.e X.m M X.mγ X.Λ ε (massAt X.m ε) (massAt M ε) (realE p') (realE p)
    (fun j => toE (w j)) μ α β i v
  rw [← massC_rule i v] at h
  refine (hostKer_word ..).trans ((congrArg _ h).trans ?_)
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### A loop, three photons and an open line -/

/-- The momenta of the segments. The momenta `k₁`, `k₃` move with `r` times the transfer. -/
noncomputable def curveE (r : ℝ) (k₁ k₃ : E4) (p' p : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℂ :=
  segE (realE p') (realE p) (castE k₁ + (r : ℂ) • (realE p' - realE p))
    (castE k₃ + (r : ℂ) • (realE p' - realE p))

/-- The three photons between the open line and the loop, with the same moving momenta. -/
noncomputable def lightM (μ Λ r : ℝ) (k₁ k₃ : E4) (p' p : Fin 4 → ℝ) : ℂ :=
  lightE μ Λ 0 (realE p' - realE p) (castE k₁ + (r : ℂ) • (realE p' - realE p))
    (castE k₃ + (r : ℂ) • (realE p' - realE p))

/-- A loop `R` which depends only on the transfer, the three photons and the open line `O`. -/
noncomputable def unitKer (μ Λ r : ℝ) (R : (Fin 3 → Fin 4) → Fin 4 → (Fin 4 → ℂ) → ℂ)
    (O : (Fin 4 → Fin 4 → ℂ) → (Fin 3 → Fin 4) → Mat) (k₁ k₃ : E4) : VertexFun := fun p' p u =>
  phase u • ∑ a, R a u (realE p' - realE p) • lightM μ Λ r k₁ k₃ p' p • O (curveE r k₁ k₃ p' p) a

/-- The factor of the loop at zero transfer. It does not contain the loop. -/
noncomputable def sideProj (μ Λ r : ℝ) (O : (Fin 4 → Fin 4 → ℂ) → (Fin 3 → Fin 4) → Mat)
    (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u : Fin 4) : ℂ :=
  linkProj 1 fun p' p v =>
    if v = u then phase u • lightM μ Λ r k₁ k₃ p' p • O (curveE r k₁ k₃ p' p) a else 0

/-- The trace of the open line at rest with the projector. -/
noncomputable def restLine (O : (Fin 4 → Fin 4 → ℂ) → (Fin 3 → Fin 4) → Mat) (k₁ k₃ : E4) :
    SoftTensor := fun a u ρ =>
  (O (segE (restE 1) (restE 1) (castE k₁) (castE k₃)) a * pauliE 1 u ρ).trace

/-- The projection at rest: `R'` is the derivative of the loop in the transfer, `R₀` the loop at
zero transfer, `T` the line at rest and `P` the projection of the photons and of the line. -/
noncomputable def mixE (φ : ℂ) (T R' : SoftTensor) (R₀ P : (Fin 3 → Fin 4) → Fin 4 → ℂ) : ℂ :=
  1 / 48 * (φ * ∑ a, ∑ u, ∑ ρ, T a u ρ * R' a u ρ) + ∑ a, ∑ u, R₀ a u * P a u

private theorem differentiableAt_affine (A v : Fin 4 → ℂ) :
    DifferentiableAt ℝ (fun t : ℝ => A + (t : ℂ) • v) 0 := by
  have h : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ)) 0 := Complex.ofRealCLM.differentiableAt
  exact (h.smul_const v).const_add A

private theorem realE_line (t : ℝ) (b : Fin 3) :
    realE (restMomentum 1 + (t / 2) • axis b) =
        restE 1 + (t : ℂ) • ((1 / 2 : ℂ) • castE (Pi.single b.succ 1)) ∧
      realE (restMomentum 1 - (t / 2) • axis b) =
        restE 1 - (t : ℂ) • ((1 / 2 : ℂ) • castE (Pi.single b.succ 1)) := by
  have h : realE ((t / 2) • axis b) = (t : ℂ) • ((1 / 2 : ℂ) • castE (Pi.single b.succ 1)) := by
    rw [realE_axis, castE_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [← h, ← realE_restMomentum]
  exact ⟨map_add realHom _ _, map_sub realHom _ _⟩

private theorem transfer_line (t : ℝ) (b : Fin 3) :
    realE (restMomentum 1 + (t / 2) • axis b) - realE (restMomentum 1 - (t / 2) • axis b) =
      (t : ℂ) • castE (Pi.single b.succ 1) := by
  rw [(realE_line t b).1, (realE_line t b).2]
  module

theorem curveE_rest (r : ℝ) (k₁ k₃ : E4) : curveE r k₁ k₃ (restMomentum 1) (restMomentum 1) =
    segE (restE 1) (restE 1) (castE k₁) (castE k₃) := by
  simp only [curveE, sub_self, smul_zero, add_zero, realE_restMomentum]

theorem differentiableAt_curveE (r : ℝ) (k₁ k₃ : E4) (b : Fin 3) (s : Fin 4) :
    DifferentiableAt ℝ (fun t : ℝ => curveE r k₁ k₃ (restMomentum 1 + (t / 2) • axis b)
      (restMomentum 1 - (t / 2) • axis b) s) 0 := by
  set e : Fin 4 → ℂ := castE (Pi.single b.succ 1) with he
  have h (t : ℝ) : curveE r k₁ k₃ (restMomentum 1 + (t / 2) • axis b)
      (restMomentum 1 - (t / 2) • axis b) s = segE (restE 1) (restE 1) (castE k₁) (castE k₃) s +
        (t : ℂ) • ((![1 / 2, 1 / 2 - r, 1 / 2 - r, -(1 / 2)] : Fin 4 → ℂ) s • e) := by
    rw [curveE, transfer_line, (realE_line t b).1, (realE_line t b).2, ← he]
    fin_cases s <;> simp only [segE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> module
  simp only [h]
  exact differentiableAt_affine _ _

private theorem differentiableAt_photon_line {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : 0 < Λ) (k : E4)
    (v : Fin 4 → ℂ) :
    DifferentiableAt ℝ (fun t : ℝ => photonAt μ Λ 0 (sqC (castE k + (t : ℂ) • v))) 0 := by
  have e : castE k + ((0 : ℝ) : ℂ) • v = castE k := by rw [ofReal_zero, zero_smul, add_zero]
  refine differentiableAt_photonAt (f := fun t : ℝ => castE k + (t : ℂ) • v)
    (differentiableAt_affine _ _) ?_ ?_ <;> simp only [e]
  · exact den_photon hμ k
  · exact den_photon hΛ k

theorem differentiableAt_lightM {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : 0 < Λ) (r : ℝ) (k₁ k₃ : E4)
    (b : Fin 3) : DifferentiableAt ℝ (fun t : ℝ => lightM μ Λ r k₁ k₃
      (restMomentum 1 + (t / 2) • axis b) (restMomentum 1 - (t / 2) • axis b)) 0 := by
  set e : Fin 4 → ℂ := castE (Pi.single b.succ 1) with he
  have e1 (t : ℝ) : castE k₁ + (r : ℂ) • ((t : ℂ) • e) = castE k₁ + (t : ℂ) • ((r : ℂ) • e) := by
    module
  have e2 (t : ℝ) : castE k₃ + (r : ℂ) • ((t : ℂ) • e) - (castE k₁ + (r : ℂ) • ((t : ℂ) • e)) =
      castE (k₃ - k₁) + (t : ℂ) • (0 : Fin 4 → ℂ) := by
    rw [castE_sub]; module
  have e3 (t : ℝ) : (t : ℂ) • e - (castE k₃ + (r : ℂ) • ((t : ℂ) • e)) =
      castE (-k₃) + (t : ℂ) • ((1 - r : ℂ) • e) := by
    have h0 : castE (-k₃) = -castE k₃ := by funext μ; simp [castE]
    rw [h0]; module
  have hh (t : ℝ) : lightM μ Λ r k₁ k₃ (restMomentum 1 + (t / 2) • axis b)
      (restMomentum 1 - (t / 2) • axis b) =
        photonAt μ Λ 0 (sqC (castE k₁ + (t : ℂ) • ((r : ℂ) • e))) *
          photonAt μ Λ 0 (sqC (castE (k₃ - k₁) + (t : ℂ) • (0 : Fin 4 → ℂ))) *
            photonAt μ Λ 0 (sqC (castE (-k₃) + (t : ℂ) • ((1 - r : ℂ) • e))) := by
    rw [lightM, transfer_line, ← he, lightE, e2, e3, e1]
  simp only [hh]
  exact ((differentiableAt_photon_line hμ hΛ _ _).fun_mul
    (differentiableAt_photon_line hμ hΛ _ _)).fun_mul (differentiableAt_photon_line hμ hΛ _ _)

open scoped Matrix.Norms.Operator in
/-- **The projection at rest of a loop, three photons and an open line.** -/
theorem linkProj_unitKer {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : 0 < Λ) (r : ℝ) {k₁ k₃ : E4}
    {R : (Fin 3 → Fin 4) → Fin 4 → (Fin 4 → ℂ) → ℂ} {R' : SoftTensor}
    {O : (Fin 4 → Fin 4 → ℂ) → (Fin 3 → Fin 4) → Mat}
    (hR : ∀ a u ρ, HasDerivAt (fun t : ℝ => R a u (castE (t • Pi.single ρ 1))) (R' a u ρ) 0)
    (hO : ∀ a (b : Fin 3), DifferentiableAt ℝ (fun t : ℝ => O (curveE r k₁ k₃
      (restMomentum 1 + (t / 2) • axis b) (restMomentum 1 - (t / 2) • axis b)) a) 0) :
    linkProj 1 (unitKer μ Λ r R O k₁ k₃) =
      mixE (photonsE μ Λ k₁ k₃) (restLine O k₁ k₃) R' (fun a u => R a u 0)
        (sideProj μ Λ r O k₁ k₃) := by
  refine (linkProj_transfer one_ne_zero (G := fun a p' p =>
    lightM μ Λ r k₁ k₃ p' p • O (curveE r k₁ k₃ p' p) a) hR fun a b i j => ?_).trans ?_
  · exact differentiableAt_smul_entry (differentiableAt_lightM hμ hΛ r k₁ k₃ b) (hO a b) i j
  · have h : lightM μ Λ r k₁ k₃ (restMomentum 1) (restMomentum 1) = photonsE μ Λ k₁ k₃ := by
      simp only [lightM, sub_self, smul_zero, add_zero, lightE_zero]
    rw [mixE]
    congr 1
    simp only [h, curveE_rest, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, restLine,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => ?_
    push_cast
    ring

/-! ### The open lines are differentiable at rest -/

section Lines

open scoped Matrix.Norms.Operator

variable {κ : ℝ → Fin 4 → Fin 4 → ℂ}

private theorem differentiableAt_bareE (hκ : ∀ s, DifferentiableAt ℝ (fun t => κ t s) 0)
    (h : ∀ s, ¬(s = 0 ∨ s = 3) → sqC (κ 0 s) + massAt 1 0 ≠ 0) (s : Fin 4) :
    DifferentiableAt ℝ (fun t => bareE 1 (massAt 1 0) (κ t) s) 0 := by
  unfold bareE
  split_ifs with hs
  · exact differentiableAt_const _
  · exact differentiableAt_propAt (hκ s) (h s hs)

private theorem differentiableAt_wordE {S : ℝ → Fin 4 → Mat}
    (h : ∀ s, DifferentiableAt ℝ (fun t => S t s) 0) (a : Fin 3 → Fin 4) :
    DifferentiableAt ℝ (fun t => wordE (S t) a) 0 :=
  (((((h 0).mul_const _).mul (h 1)).mul_const _ |>.mul (h 2)).mul_const _).mul (h 3)

private theorem differentiableAt_dressedE (hκ : ∀ s, DifferentiableAt ℝ (fun t => κ t s) 0)
    (h : ∀ s, ¬(s = 0 ∨ s = 3) → sqC (κ 0 s) + massAt 1 0 ≠ 0) {l : Fin 4 → ℂ}
    (hl : ∀ s, sqC (κ 0 s + l) + massAt 1 0 ≠ 0) (τ i j s : Fin 4) :
    DifferentiableAt ℝ (fun t => dressedE 1 (massAt 1 0) (κ t) l τ i j s) 0 := by
  have hb := differentiableAt_bareE hκ h s
  have hp : DifferentiableAt ℝ (fun t => propAt 1 (massAt 1 0) (κ t s + l)) 0 :=
    differentiableAt_propAt ((hκ s).add_const l) (hl s)
  unfold dressedE
  by_cases h1 : s < i ∨ j < s
  · simpa only [h1, ite_true] using hb
  · have h2 : DifferentiableAt ℝ
        (fun t => if s = i then bareE 1 (massAt 1 0) (κ t) s * gammaE τ else 1) 0 := by
      split_ifs
      · exact hb.mul_const _
      · exact differentiableAt_const _
    have h3 : DifferentiableAt ℝ
        (fun t => if s = j then gammaE τ * bareE 1 (massAt 1 0) (κ t) s else 1) 0 := by
      split_ifs
      · exact hb.const_mul _
      · exact differentiableAt_const _
    simp only [h1, ite_false]
    exact (h2.mul hp).mul h3

variable {k₁ k₃ : E4} (r : ℝ)

private theorem curve_zero (b : Fin 3) (s : Fin 4) :
    curveE r k₁ k₃ (restMomentum 1 + ((0 : ℝ) / 2) • axis b)
      (restMomentum 1 - ((0 : ℝ) / 2) • axis b) s = restE 1 - castE (segment k₁ k₃ s) := by
  rw [zero_div, zero_smul, add_zero, sub_zero, curveE_rest, segE_rest]

private theorem segment_ne (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) (s : Fin 4) (hs : ¬(s = 0 ∨ s = 3)) :
    segment k₁ k₃ s ≠ 0 := by
  fin_cases s
  · exact absurd (Or.inl rfl) hs
  · exact h₁
  · exact h₃
  · exact absurd (Or.inr rfl) hs

theorem differentiableAt_chordE (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) {l : E4}
    (hl : ∀ s, segment k₁ k₃ s ≠ l) (c : Fin 4 × Fin 4) (a : Fin 3 → Fin 4) (b : Fin 3) :
    DifferentiableAt ℝ (fun t : ℝ => chordE 1 (massAt 1 0) (curveE r k₁ k₃
      (restMomentum 1 + (t / 2) • axis b) (restMomentum 1 - (t / 2) • axis b)) (castE l) c a)
        0 := by
  unfold chordE
  refine DifferentiableAt.fun_sum fun τ _ => differentiableAt_wordE (fun s =>
    differentiableAt_dressedE (differentiableAt_curveE r k₁ k₃ b) (fun s hs => ?_) (fun s => ?_)
      τ c.1 c.2 s) a
  · rw [curve_zero, den_restE]
    exact electronDen_ne (segment_ne h₁ h₃ s hs) 1
  · have e : restE 1 - castE (segment k₁ k₃ s) + castE l =
        restE 1 - castE (segment k₁ k₃ s - l) := by
      rw [castE_sub]; abel
    rw [curve_zero, e, den_restE]
    exact electronDen_ne (sub_ne_zero.2 (hl s)) 1

theorem differentiableAt_plainE (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) (a : Fin 3 → Fin 4) (b : Fin 3) :
    DifferentiableAt ℝ (fun t : ℝ => plainE 1 (massAt 1 0) (curveE r k₁ k₃
      (restMomentum 1 + (t / 2) • axis b) (restMomentum 1 - (t / 2) • axis b)) a) 0 := by
  unfold plainE
  refine differentiableAt_wordE (fun s =>
    differentiableAt_bareE (differentiableAt_curveE r k₁ k₃ b) (fun s hs => ?_) s) a
  rw [curve_zero, den_restE]
  exact electronDen_ne (segment_ne h₁ h₃ s hs) 1

theorem differentiableAt_massE (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) (q : Fin 4) (a : Fin 3 → Fin 4)
    (b : Fin 3) : DifferentiableAt ℝ (fun t : ℝ => massE 1 (massAt 1 0) (curveE r k₁ k₃
      (restMomentum 1 + (t / 2) • axis b) (restMomentum 1 - (t / 2) • axis b)) q a) 0 := by
  unfold massE
  refine differentiableAt_wordE (fun s => ?_) a
  have h := differentiableAt_bareE (differentiableAt_curveE r k₁ k₃ b) (fun s hs => by
    rw [curve_zero, den_restE]
    exact electronDen_ne (segment_ne h₁ h₃ s hs) 1) s
  refine h.mul ?_
  split_ifs
  · exact h
  · exact differentiableAt_const _

end Lines

/-! ### Units of the electron mass -/

section Units

variable {m : ℝ}

private theorem propAt_unit (hm : m ≠ 0) (v : Fin 4 → ℂ) : propAt m (massAt m 0) ((m : ℂ) • v) =
    (m : ℂ)⁻¹ • propAt 1 (massAt 1 0) v := by
  simpa using propAt_scale hm 1 v

theorem segE_scale (x : ℂ) (q' q k₁ k₃ : Fin 4 → ℂ) :
    segE (x • q') (x • q) (x • k₁) (x • k₃) = fun s => x • segE q' q k₁ k₃ s := by
  funext s
  fin_cases s <;> simp [segE, smul_sub]

theorem chordE_scale (hm : m ≠ 0) (κ : Fin 4 → Fin 4 → ℂ) (l : Fin 4 → ℂ) (c : Fin 8)
    (a : Fin 3 → Fin 4) :
    chordE m (massAt m 0) (fun s => (m : ℂ) • κ s) ((m : ℂ) • l) (placeC c) a =
      ((m : ℂ) ^ 4)⁻¹ • chordE 1 (massAt 1 0) κ l (placeC c) a := by
  rw [chordE, chordE, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [wordE, dressedE, bareE, ← smul_add, propAt_unit hm]
  generalize propAt 1 (massAt 1 0) (κ 0 + l) = A₀
  generalize propAt 1 (massAt 1 0) (κ 1 + l) = A₁
  generalize propAt 1 (massAt 1 0) (κ 2 + l) = A₂
  generalize propAt 1 (massAt 1 0) (κ 3 + l) = A₃
  generalize propAt 1 (massAt 1 0) (κ 1) = B₁
  generalize propAt 1 (massAt 1 0) (κ 2) = B₂
  have e : ((m : ℂ) ^ 4)⁻¹ = (m : ℂ)⁻¹ * ((m : ℂ)⁻¹ * ((m : ℂ)⁻¹ * (m : ℂ)⁻¹)) := by
    simp only [← mul_inv]; congr 1; ring
  rw [e]
  fin_cases c <;> simp [placeC, smul_smul, mul_assoc]

theorem plainE_scale (hm : m ≠ 0) (κ : Fin 4 → Fin 4 → ℂ) (a : Fin 3 → Fin 4) :
    plainE m (massAt m 0) (fun s => (m : ℂ) • κ s) a =
      ((m : ℂ) ^ 2)⁻¹ • plainE 1 (massAt 1 0) κ a := by
  simp only [plainE, wordE, bareE, propAt_unit hm]
  have e : ((m : ℂ) ^ 2)⁻¹ = (m : ℂ)⁻¹ * (m : ℂ)⁻¹ := by rw [← mul_inv, pow_two]
  rw [e]
  simp [smul_smul]

theorem massE_scale (hm : m ≠ 0) (κ : Fin 4 → Fin 4 → ℂ) (v : Fin 2) (a : Fin 3 → Fin 4) :
    massE m (massAt m 0) (fun s => (m : ℂ) • κ s) (segM v) a =
      ((m : ℂ) ^ 3)⁻¹ • massE 1 (massAt 1 0) κ (segM v) a := by
  simp only [massE, wordE, bareE, propAt_unit hm]
  have e : ((m : ℂ) ^ 3)⁻¹ = (m : ℂ)⁻¹ * ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) := by
    simp only [← mul_inv]; congr 1; ring
  rw [e]
  fin_cases v <;> simp [segM, smul_smul, mul_assoc]

theorem fourE_units (hm : m ≠ 0) (i : Fin 6) (y : ℝ) (Δ k₁ k₃ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u : Fin 4) : fourE i (m * y) (massAt (m * y) 0) ((m : ℂ) • Δ) ((m : ℂ) • k₁) ((m : ℂ) • k₃)
      ((m : ℂ) • L) a u = ((m : ℂ) ^ 4)⁻¹ * fourE i y (massAt y 0) Δ k₁ k₃ L a u := by
  have h (j : Fin 3) : threeE ((m : ℂ) • Δ) ((m : ℂ) • k₁) ((m : ℂ) • k₃) j =
      (m : ℂ) • threeE Δ k₁ k₃ j := by
    fin_cases j <;> simp [threeE, smul_sub]
  simp only [fourE, h, ← smul_add, ← smul_sub, propAt_scale hm, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  rw [← inv_pow]
  ring

/-- The moved loop momenta in Euclidean components, in units of `m`. -/
theorem toE_moved {n : ℕ} (m : ℝ) (w : Fin n → ℝ) (x : Fin n → E4) (p' p : Fin 4 → ℝ)
    (s : Fin n) : toE (fun ν => shiftPt I 0 (m • x) s ν +
        (w s : ℂ) * (((m • p') ν - (m • p) ν : ℝ) : ℂ)) =
      (m : ℂ) • (castE (x s) + (w s : ℂ) • (realE p' - realE p)) := by
  funext μ
  have h := congrFun (toE_shift_scale m x s) μ
  refine Fin.cases (fun h => ?_) (fun j h => ?_) μ h <;>
    simp only [toE, realE, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul] at h ⊢ <;> push_cast <;> linear_combination h

end Units

/-! ### The graphs -/

/-- The loop with the sum over its masses, in units of the electron mass. -/
noncomputable def loopM (X : Params) (r : ℝ) (i : Fin 6) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4)
    (u : Fin 4) (Δ : Fin 4 → ℂ) : ℂ := ∑ f, ((flavors X).coeff f : ℂ) *
  fourE i ((flavors X).mass f / X.m) (massAt ((flavors X).mass f / X.m) 0) Δ
    (castE k₁ + (r : ℂ) • Δ) (castE k₃ + (r : ℂ) • Δ) (castE L) a u

/-- The derivative of this loop in the transfer. -/
noncomputable def softM (X : Params) (r : ℝ) (i : Fin 6) (k₁ k₃ L : E4) : SoftTensor :=
  fun a u ρ => ∑ f, ((flavors X).coeff f : ℂ) *
    (fourSoft i ((flavors X).mass f / X.m) k₁ k₃ L a u ρ +
      r * fourSlope i ((flavors X).mass f / X.m) k₁ k₃ L a u ρ)

theorem hasDerivAt_loopM {X : Params} (hM : ∀ f, (flavors X).mass f / X.m ≠ 0) (r : ℝ) (i : Fin 6)
    (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    HasDerivAt (fun t : ℝ => loopM X r i k₁ k₃ L a u (castE (t • Pi.single ρ 1)))
      (softM X r i k₁ k₃ L a u ρ) 0 :=
  HasDerivAt.fun_sum fun f _ =>
    (hasDerivAt_fourE_moved i (hM f) r k₁ k₃ L a u ρ).const_mul _

private theorem sum_mass_smul {F A : Type*} [Fintype F] [Fintype A] (c : F → ℂ) (K φ ph li : ℂ)
    (R : F → A → ℂ) (O : A → Mat) :
    -∑ f, c f • (K * φ) • ∑ a, (ph * li * R f a) • O a =
      φ • ∑ a, (-K * ph * ∑ f, c f * R f a) • li • O a := by
  simp only [Finset.smul_sum, smul_smul, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← neg_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • O a) ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

private theorem powers_chord (K φ m a b d : ℂ) :
    K * φ * ((m ^ 2)⁻¹ * a * ((m ^ 6)⁻¹ * b) * ((m ^ 4)⁻¹ * d) * (m ^ 4)⁻¹) =
      K * (m ^ 16)⁻¹ * φ * (a * b * d) := by ring

private theorem powers_plain (K φ m b d : ℂ) :
    K * φ * (1 * ((m ^ 6)⁻¹ * b) * ((m ^ 4)⁻¹ * d) * (m ^ 2)⁻¹) =
      K * (m ^ 12)⁻¹ * φ * (1 * b * d) := by ring

private theorem powers_mass (K φ m b d : ℂ) :
    K * φ * (1 * ((m ^ 6)⁻¹ * b) * ((m ^ 4)⁻¹ * d) * (m ^ 3)⁻¹) =
      K * (m ^ 13)⁻¹ * φ * (1 * b * d) := by ring

/-- A constant factor of the loop. -/
theorem mixE_mul (C φ : ℂ) (T R' : SoftTensor) (R₀ P : (Fin 3 → Fin 4) → Fin 4 → ℂ) :
    mixE φ T (fun a u ρ => C * R' a u ρ) (fun a u => C * R₀ a u) P = C * mixE φ T R' R₀ P := by
  have h1 : ∑ a, ∑ u, ∑ ρ, T a u ρ * (C * R' a u ρ) = C * ∑ a, ∑ u, ∑ ρ, T a u ρ * R' a u ρ := by
    simp only [Finset.mul_sum, mul_left_comm]
  have h2 : ∑ a, ∑ u, C * R₀ a u * P a u = C * ∑ a, ∑ u, R₀ a u * P a u := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [mixE, mixE, h1, h2]
  ring

variable {X : Params}

/-- **A graph with the additional photon** in units of the electron mass. -/
theorem movedKer_chordC (hm : 0 < X.m) (r : ℝ) (i : Fin 6) (c : Fin 8) (x : Fin 4 → E4) :
    (fun p' p => movedKer (chordC i c) X ![r, 0, 0, 0] (shiftPt I 0 (X.m • x)) (X.m • p')
        (X.m • p)) =
      unitKer (X.mγ / X.m) (X.Λ / X.m) r (fun a u Δ =>
        -(Mixed.norm 4 * (I * X.e ^ 9) * ((X.m : ℂ) ^ 16)⁻¹) *
          photonE (X.mγ / X.m) (X.Λ / X.m) (sqE (x 3)) *
            loopM X r i (x 0) (x 0 + x 1) (x 2) a u Δ)
        (fun κ a => chordE 1 (massAt 1 0) κ (castE (x 3)) (placeC c) a) (x 0) (x 0 + x 1) := by
  have hm' : X.m ≠ 0 := hm.ne'
  have hmc : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm'
  funext p' p u
  set Δ := realE p' - realE p with hΔ
  have e1 := photonAt_scale X.m (X.mγ / X.m) (X.Λ / X.m) (castE (x 3))
  have e2 := lightE_scale X.m (X.mγ / X.m) (X.Λ / X.m) Δ (castE (x 0) + (r : ℂ) • Δ)
    (castE (x 0 + x 1) + (r : ℂ) • Δ)
  rw [mul_div_cancel₀ _ hm', mul_div_cancel₀ _ hm'] at e1 e2
  have e3 (f : Fields) (a : Fin 3 → Fin 4) := fourE_units hm' i ((flavors X).mass f / X.m) Δ
    (castE (x 0) + (r : ℂ) • Δ) (castE (x 0 + x 1) + (r : ℂ) • Δ) (castE (x 2)) a u
  simp only [mul_div_cancel₀ _ hm'] at e3
  have ea : castE (x 0) + (r : ℂ) • Δ + castE (x 1) = castE (x 0 + x 1) + (r : ℂ) • Δ := by
    have : castE (x 0 + x 1) = castE (x 0) + castE (x 1) := by funext μ; simp [castE]
    rw [this]; abel
  have key (f : Fields) : hostKer (chordC i c) X ((flavors X).mass f) 0 (fun s ν =>
      shiftPt I 0 (X.m • x) s ν + ((![r, 0, 0, 0] : Fin 4 → ℝ) s : ℂ) *
        (((X.m • p') ν - (X.m • p) ν : ℝ) : ℂ)) (X.m • p') (X.m • p) u =
      (Mixed.norm 4 * (I * X.e ^ 9) * ((X.m : ℂ) ^ 16)⁻¹ * phase u) • ∑ a : Fin 3 → Fin 4,
        (photonE (X.mγ / X.m) (X.Λ / X.m) (sqE (x 3)) *
          lightM (X.mγ / X.m) (X.Λ / X.m) r (x 0) (x 0 + x 1) p' p *
            fourE i ((flavors X).mass f / X.m) (massAt ((flavors X).mass f / X.m) 0) Δ
              (castE (x 0) + (r : ℂ) • Δ) (castE (x 0 + x 1) + (r : ℂ) • Δ) (castE (x 2)) a u) •
          chordE 1 (massAt 1 0) (curveE r (x 0) (x 0 + x 1) p' p) (castE (x 3)) (placeC c) a := by
    obtain ⟨w, hw⟩ : ∃ w : Fin 4 → ℝ, w = ![r, 0, 0, 0] := ⟨_, rfl⟩
    rw [← hw]
    rw [hostKer_chordC]
    simp only [toE_moved X.m w x p' p]
    have w0 : w 0 = r := by rw [hw]; rfl
    have w1 : w 1 = 0 := by rw [hw]; rfl
    have w2 : w 2 = 0 := by rw [hw]; rfl
    have w3 : w 3 = 0 := by rw [hw]; rfl
    simp only [w0, w1, w2, w3, ofReal_zero, zero_smul, add_zero, realE_scale, ← smul_sub,
      ← smul_add, ← hΔ, ea, e1, e2, e3, segE_scale, chordE_scale hm', photonAt_castE]
    rw [lightM, curveE, ← hΔ]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ => congrArg (· • _) (powers_chord ..)
  change -∑ f, ((flavors X).coeff f : ℂ) • _ = _
  simp only [key]
  exact sum_mass_smul ..

/-- **The graph without additional photon** in units of the electron mass. -/
theorem movedKer_plain (hm : 0 < X.m) (i : Fin 6) (x : Fin 3 → E4) :
    (fun p' p => movedKer (plain i) X 0 (shiftPt I 0 (X.m • x)) (X.m • p') (X.m • p)) =
      unitKer (X.mγ / X.m) (X.Λ / X.m) 0 (fun a u Δ =>
        -(Mixed.norm 3 * (-(X.e : ℂ) ^ 7) * ((X.m : ℂ) ^ 12)⁻¹) * 1 *
            loopM X 0 i (x 0) (x 0 + x 1) (x 2) a u Δ)
        (plainE 1 (massAt 1 0)) (x 0) (x 0 + x 1) := by
  have hm' : X.m ≠ 0 := hm.ne'
  have hmc : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm'
  funext p' p u
  set Δ := realE p' - realE p with hΔ
  have e2 := lightE_scale X.m (X.mγ / X.m) (X.Λ / X.m) Δ (castE (x 0)) (castE (x 0 + x 1))
  rw [mul_div_cancel₀ _ hm', mul_div_cancel₀ _ hm'] at e2
  have e3 (f : Fields) (a : Fin 3 → Fin 4) := fourE_units hm' i ((flavors X).mass f / X.m) Δ
    (castE (x 0)) (castE (x 0 + x 1)) (castE (x 2)) a u
  simp only [mul_div_cancel₀ _ hm'] at e3
  have ea : castE (x 0) + castE (x 1) = castE (x 0 + x 1) := by funext μ; simp [castE]
  have key (f : Fields) : hostKer (plain i) X ((flavors X).mass f) 0 (fun s ν =>
      shiftPt I 0 (X.m • x) s ν + ((0 : Fin 3 → ℝ) s : ℂ) *
        (((X.m • p') ν - (X.m • p) ν : ℝ) : ℂ)) (X.m • p') (X.m • p) u =
      (Mixed.norm 3 * (-(X.e : ℂ) ^ 7) * ((X.m : ℂ) ^ 12)⁻¹ * phase u) • ∑ a : Fin 3 → Fin 4,
        (1 * lightM (X.mγ / X.m) (X.Λ / X.m) 0 (x 0) (x 0 + x 1) p' p *
            fourE i ((flavors X).mass f / X.m) (massAt ((flavors X).mass f / X.m) 0) Δ
              (castE (x 0) + ((0 : ℝ) : ℂ) • Δ) (castE (x 0 + x 1) + ((0 : ℝ) : ℂ) • Δ)
                (castE (x 2)) a u) •
          plainE 1 (massAt 1 0) (curveE 0 (x 0) (x 0 + x 1) p' p) a := by
    rw [hostKer_plain]
    simp only [toE_moved X.m 0 x p' p]
    simp only [Pi.zero_apply, ofReal_zero, zero_smul, add_zero, realE_scale, ← smul_sub,
      ← smul_add, ← hΔ, ea, e2, e3, segE_scale, plainE_scale hm']
    simp only [lightM, curveE, ← hΔ, ofReal_zero, zero_smul, add_zero, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ => congrArg (· • _) (powers_plain ..)
  change -∑ f, ((flavors X).coeff f : ℂ) • _ = _
  simp only [key]
  exact sum_mass_smul ..

/-- **A graph with a mass insertion** in units of the electron mass. -/
theorem movedKer_massC (hm : 0 < X.m) (r : ℝ) (i : Fin 6) (v : Fin 2) (x : Fin 3 → E4) :
    (fun p' p => movedKer (massC i v) X ![r, 0, 0] (shiftPt I 0 (X.m • x)) (X.m • p')
        (X.m • p)) =
      unitKer (X.mγ / X.m) (X.Λ / X.m) r (fun a u Δ =>
        -(Mixed.norm 3 * (I * X.e ^ 7) * ((X.m : ℂ) ^ 13)⁻¹) * 1 *
            loopM X r i (x 0) (x 0 + x 1) (x 2) a u Δ)
        (fun κ a => massE 1 (massAt 1 0) κ (segM v) a) (x 0) (x 0 + x 1) := by
  have hm' : X.m ≠ 0 := hm.ne'
  have hmc : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm'
  funext p' p u
  set Δ := realE p' - realE p with hΔ
  have e2 := lightE_scale X.m (X.mγ / X.m) (X.Λ / X.m) Δ (castE (x 0) + (r : ℂ) • Δ)
    (castE (x 0 + x 1) + (r : ℂ) • Δ)
  rw [mul_div_cancel₀ _ hm', mul_div_cancel₀ _ hm'] at e2
  have e3 (f : Fields) (a : Fin 3 → Fin 4) := fourE_units hm' i ((flavors X).mass f / X.m) Δ
    (castE (x 0) + (r : ℂ) • Δ) (castE (x 0 + x 1) + (r : ℂ) • Δ) (castE (x 2)) a u
  simp only [mul_div_cancel₀ _ hm'] at e3
  have ea : castE (x 0) + (r : ℂ) • Δ + castE (x 1) = castE (x 0 + x 1) + (r : ℂ) • Δ := by
    have : castE (x 0 + x 1) = castE (x 0) + castE (x 1) := by funext μ; simp [castE]
    rw [this]; abel
  have key (f : Fields) : hostKer (massC i v) X ((flavors X).mass f) 0 (fun s ν =>
      shiftPt I 0 (X.m • x) s ν + ((![r, 0, 0] : Fin 3 → ℝ) s : ℂ) *
        (((X.m • p') ν - (X.m • p) ν : ℝ) : ℂ)) (X.m • p') (X.m • p) u =
      (Mixed.norm 3 * (I * X.e ^ 7) * ((X.m : ℂ) ^ 13)⁻¹ * phase u) • ∑ a : Fin 3 → Fin 4,
        (1 * lightM (X.mγ / X.m) (X.Λ / X.m) r (x 0) (x 0 + x 1) p' p *
            fourE i ((flavors X).mass f / X.m) (massAt ((flavors X).mass f / X.m) 0) Δ
              (castE (x 0) + (r : ℂ) • Δ) (castE (x 0 + x 1) + (r : ℂ) • Δ) (castE (x 2)) a u) •
          massE 1 (massAt 1 0) (curveE r (x 0) (x 0 + x 1) p' p) (segM v) a := by
    obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = ![r, 0, 0] := ⟨_, rfl⟩
    rw [← hw]
    rw [hostKer_massC]
    simp only [toE_moved X.m w x p' p]
    have w0 : w 0 = r := by rw [hw]; rfl
    have w1 : w 1 = 0 := by rw [hw]; rfl
    have w2 : w 2 = 0 := by rw [hw]; rfl
    simp only [w0, w1, w2, ofReal_zero, zero_smul, add_zero, realE_scale, ← smul_sub,
      ← smul_add, ← hΔ, ea, e2, e3, segE_scale, massE_scale hm']
    rw [lightM, curveE, ← hΔ]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ => congrArg (· • _) (powers_mass ..)
  change -∑ f, ((flavors X).coeff f : ℂ) • _ = _
  simp only [key]
  exact sum_mass_smul ..

/-! ### The projection of the graphs -/

theorem unit_mass_ne (h : Regulated X) (f : Fields) : (flavors X).mass f / X.m ≠ 0 :=
  (div_pos (mass_pos h f) h.hm).ne'

/-- **The projection at rest of a graph with the additional photon.** The momentum `l` of the
photon in the graph is `-l` in the definition of the open line. -/
theorem linkProj_chordC (h : Regulated X) (r : ℝ) (i : Fin 6) (c : Fin 8) {k₁ k₃ l : E4}
    (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) (hl : ∀ s, segment k₁ k₃ s ≠ l) (L : E4) :
    linkProj X.m (movedKer (chordC i c) X ![r, 0, 0, 0]
        (shiftPt I 0 (X.m • ![k₁, k₃ - k₁, L, l]))) =
      -(Mixed.norm 4 * (I * X.e ^ 9) * ((X.m : ℂ) ^ 16)⁻¹) *
        photonE (X.mγ / X.m) (X.Λ / X.m) (sqE l) *
          mixE (photonsE (X.mγ / X.m) (X.Λ / X.m) k₁ k₃)
            (fun a u ρ => ∑ ν, lineWord (dressed (segment k₁ k₃) (-l) ν (placeC c).1 (placeC c).2)
              a u ρ)
            (softM X r i k₁ k₃ L) (fun a u => loopM X r i k₁ k₃ L a u 0)
            (sideProj (X.mγ / X.m) (X.Λ / X.m) r
              (fun κ a => chordE 1 (massAt 1 0) κ (castE l) (placeC c) a) k₁ k₃) := by
  have hm' : X.m ≠ 0 := h.hm.ne'
  set C : ℂ := -(Mixed.norm 4 * (I * X.e ^ 9) * ((X.m : ℂ) ^ 16)⁻¹) *
    photonE (X.mγ / X.m) (X.Λ / X.m) (sqE l) with hC
  have key : (fun p' p => movedKer (chordC i c) X ![r, 0, 0, 0]
      (shiftPt I 0 (X.m • ![k₁, k₃ - k₁, L, l])) (X.m • p') (X.m • p)) =
        unitKer (X.mγ / X.m) (X.Λ / X.m) r (fun a u Δ => C * loopM X r i k₁ k₃ L a u Δ)
          (fun κ a => chordE 1 (massAt 1 0) κ (castE l) (placeC c) a) k₁ k₃ := by
    have e := movedKer_chordC h.hm r i c ![k₁, k₃ - k₁, L, l]
    have hx : (![k₁, k₃ - k₁, L, l] : Fin 4 → E4) 0 + (![k₁, k₃ - k₁, L, l] : Fin 4 → E4) 1 = k₃ :=
      add_sub_cancel k₁ k₃
    rw [hx] at e
    exact e
  rw [show linkProj X.m = linkProj (X.m * 1) by rw [mul_one], linkProj_scale hm', key,
    linkProj_unitKer (div_pos h.hγ h.hm) (div_pos h.hΛ h.hm) r
      (fun a u ρ => (hasDerivAt_loopM (unit_mass_ne h) r i k₁ k₃ L a u ρ).const_mul C)
      (differentiableAt_chordE r h₁ h₃ hl (placeC c)), mixE_mul]
  have hT : restLine (fun κ a => chordE 1 (massAt 1 0) κ (castE l) (placeC c) a) k₁ k₃ =
      fun a u ρ => ∑ ν, lineWord (dressed (segment k₁ k₃) (-l) ν (placeC c).1 (placeC c).2)
        a u ρ := by
    have hn : castE l = -castE (-l) := by funext μ; simp [castE]
    funext a u ρ
    rw [restLine, hn]
    exact trace_chordE k₁ k₃ (-l) (placeC c) a u ρ
  rw [hT]

/-- **The projection at rest of the graph without additional photon.** -/
theorem linkProj_plain (h : Regulated X) (i : Fin 6) {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0)
    (L : E4) :
    linkProj X.m (movedKer (plain i) X 0 (shiftPt I 0 (X.m • ![k₁, k₃ - k₁, L]))) =
      -(Mixed.norm 3 * (-(X.e : ℂ) ^ 7) * ((X.m : ℂ) ^ 12)⁻¹) *
        mixE (photonsE (X.mγ / X.m) (X.Λ / X.m) k₁ k₃) (electronLine 1 k₁ k₃)
          (softM X 0 i k₁ k₃ L) (fun a u => loopM X 0 i k₁ k₃ L a u 0)
          (sideProj (X.mγ / X.m) (X.Λ / X.m) 0 (plainE 1 (massAt 1 0)) k₁ k₃) := by
  have hm' : X.m ≠ 0 := h.hm.ne'
  set C : ℂ := -(Mixed.norm 3 * (-(X.e : ℂ) ^ 7) * ((X.m : ℂ) ^ 12)⁻¹) with hC
  have key : (fun p' p => movedKer (plain i) X 0
      (shiftPt I 0 (X.m • ![k₁, k₃ - k₁, L])) (X.m • p') (X.m • p)) =
        unitKer (X.mγ / X.m) (X.Λ / X.m) 0 (fun a u Δ => C * loopM X 0 i k₁ k₃ L a u Δ)
          (plainE 1 (massAt 1 0)) k₁ k₃ := by
    have e := movedKer_plain h.hm i ![k₁, k₃ - k₁, L]
    have hx : (![k₁, k₃ - k₁, L] : Fin 3 → E4) 0 + (![k₁, k₃ - k₁, L] : Fin 3 → E4) 1 = k₃ :=
      add_sub_cancel k₁ k₃
    rw [hx] at e
    simp only [mul_one] at e
    exact e
  rw [show linkProj X.m = linkProj (X.m * 1) by rw [mul_one], linkProj_scale hm', key,
    linkProj_unitKer (div_pos h.hγ h.hm) (div_pos h.hΛ h.hm) 0
      (fun a u ρ => (hasDerivAt_loopM (unit_mass_ne h) 0 i k₁ k₃ L a u ρ).const_mul C)
      (differentiableAt_plainE 0 h₁ h₃), mixE_mul]
  have hT : restLine (plainE 1 (massAt 1 0)) k₁ k₃ = electronLine 1 k₁ k₃ := by
    funext a u ρ
    exact trace_plainE k₁ k₃ a u ρ
  rw [hT]

/-- **The projection at rest of a graph with a mass insertion.** The sum over `v` of the third
argument of `mixE` is `massLine` (`trace_massE`). -/
theorem linkProj_massC (h : Regulated X) (r : ℝ) (i : Fin 6) (v : Fin 2) {k₁ k₃ : E4}
    (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) (L : E4) :
    linkProj X.m (movedKer (massC i v) X ![r, 0, 0] (shiftPt I 0 (X.m • ![k₁, k₃ - k₁, L]))) =
      -(Mixed.norm 3 * (I * X.e ^ 7) * ((X.m : ℂ) ^ 13)⁻¹) *
        mixE (photonsE (X.mγ / X.m) (X.Λ / X.m) k₁ k₃)
          (restLine (fun κ a => massE 1 (massAt 1 0) κ (segM v) a) k₁ k₃)
          (softM X r i k₁ k₃ L) (fun a u => loopM X r i k₁ k₃ L a u 0)
          (sideProj (X.mγ / X.m) (X.Λ / X.m) r
            (fun κ a => massE 1 (massAt 1 0) κ (segM v) a) k₁ k₃) := by
  have hm' : X.m ≠ 0 := h.hm.ne'
  set C : ℂ := -(Mixed.norm 3 * (I * X.e ^ 7) * ((X.m : ℂ) ^ 13)⁻¹) with hC
  have key : (fun p' p => movedKer (massC i v) X ![r, 0, 0]
      (shiftPt I 0 (X.m • ![k₁, k₃ - k₁, L])) (X.m • p') (X.m • p)) =
        unitKer (X.mγ / X.m) (X.Λ / X.m) r (fun a u Δ => C * loopM X r i k₁ k₃ L a u Δ)
          (fun κ a => massE 1 (massAt 1 0) κ (segM v) a) k₁ k₃ := by
    have e := movedKer_massC h.hm r i v ![k₁, k₃ - k₁, L]
    have hx : (![k₁, k₃ - k₁, L] : Fin 3 → E4) 0 + (![k₁, k₃ - k₁, L] : Fin 3 → E4) 1 = k₃ :=
      add_sub_cancel k₁ k₃
    rw [hx] at e
    simp only [mul_one] at e
    exact e
  rw [show linkProj X.m = linkProj (X.m * 1) by rw [mul_one], linkProj_scale hm', key,
    linkProj_unitKer (div_pos h.hγ h.hm) (div_pos h.hΛ h.hm) r
      (fun a u ρ => (hasDerivAt_loopM (unit_mass_ne h) r i k₁ k₃ L a u ρ).const_mul C)
      (differentiableAt_massE r h₁ h₃ (segM v)), mixE_mul]

end QED.FourLoop.OpenPhoton

end
