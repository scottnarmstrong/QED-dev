/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopWordB
public import QED.FourLoop.SetFour.InnerLineProj
public import QED.FourLoop.SetThree.RotateLowRead

/-!
# The projection at rest of a line times a loop

The Pauli projection of a vertex function contains its value and its first derivative in the
momentum transfer at rest. For the graphs of IV(b) the external photon is on the loop, and the loop
depends only on the transfer.

* `linkProj_transfer`: for a sum of loops times lines the projection is the line at rest, with the
  projector `pauliE`, times the derivative of the loop, plus the loop at zero transfer times a
  factor `linkProj` that does not contain the loop;
* `hasDerivAt_ringE`: the derivative of the loop of a graph is `softRing`;
* `trace_openE`: the open line at rest with the projector is `electronLine`.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl
open QED.TotalProof.Lbl.Word (phase gamma_eq metric_phase phase_ne)
open QED.OrderNine
open QED.ChainPilot.Mixed (basis realize Linear)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ThreeLoopE.SetETrace (seCovPauliValue)
open QED.ThreeLoopD.SetDTrace (sdRestSpinSum)
open QED.ChainProof.SetECtNumLink (axis linkProj)
open QED.ChainProof.SetECtProj (seLin ProjIx linkProj_eq_seLin)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.FourLoop.SetThree (jet linkProj_jet)
open QED.FourLoop.InnerLight (toE realE realHom propAt photonAt sqC electronAt
  hasDerivAt_electronAt)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### The projector -/

private theorem numE_restE (y : ℝ) : numE y (restE y) = (y : ℂ) • sdRestSpinSum := by
  have h : (I * y * I : ℂ) = -y := by linear_combination (y : ℂ) * I_mul_I
  simp [sdRestSpinSum, numE, slashE, restE, Fin.sum_univ_four, gammaE, smul_smul, h, smul_add]

private theorem spin_time (u : Fin 4) :
    sdRestSpinSum * (gammaE 0 * gammaE u - gammaE u * gammaE 0) * sdRestSpinSum = 0 := by
  have h0 : Dirac.gamma 0 * Dirac.gamma 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Dirac.gamma, Matrix.mul_apply, Fin.sum_univ_four]
  by_cases hu : u = 0
  · subst hu; simp
  have h1 := Word.gammaE_anticomm 0 u
  rw [ite_eq_right (Ne.symm hu), zero_smul] at h1
  have e0 : gammaE 0 = (-I) • Dirac.gamma 0 := by simp [gammaE]
  have h2 : Dirac.gamma 0 * gammaE u = -(gammaE u * Dirac.gamma 0) := by
    rw [e0, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_eq_zero] at h1
    exact eq_neg_of_add_eq_zero_left (h1.resolve_left (neg_ne_zero.2 I_ne_zero))
  have h3 : ((1 : Mat) + Dirac.gamma 0) * (gammaE u * Dirac.gamma 0) *
      (1 + Dirac.gamma 0) = 0 := by
    generalize gammaE u = b at h2
    generalize Dirac.gamma 0 = g at h0 h2
    have e : (1 + g) * (b * g) * (1 + g) = b * g + b * (g * g) + g * b * g + g * b * (g * g) := by
      noncomm_ring
    rw [e, h0, h2, Matrix.neg_mul, Matrix.mul_assoc, h0]
    simp
  have h4 : gammaE 0 * gammaE u - gammaE u * gammaE 0 =
      (2 * I) • (gammaE u * Dirac.gamma 0) := by
    rw [e0, Matrix.smul_mul, Matrix.mul_smul, h2]
    module
  rw [h4, sdRestSpinSum, Matrix.mul_smul, Matrix.smul_mul, h3, smul_zero]

/-- The projector has no component with a time derivative. -/
theorem pauliE_time (y : ℝ) (u : Fin 4) : pauliE y u 0 = 0 := by
  rw [pauliE, numE_restE]
  simp only [Matrix.smul_mul, Matrix.mul_smul, spin_time, smul_zero]

/-- The projection of a vertex function that vanishes at rest. The indices of the external photon
carry the factors `phase`. -/
theorem seCovPauliValue_transfer {y : ℝ} (hy : y ≠ 0) (N : Fin 4 → Fin 4 → Mat) :
    seCovPauliValue (fun _ => 0) (fun a u => (y : ℂ) • phase u • N u a.succ) =
      1 / (48 * y) * ∑ u, ∑ ρ, (N u ρ * pauliE y u ρ).trace := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy
  have hl (u : Fin 4) : phase u • Dirac.gammaLower u = gammaE u := by
    fin_cases u <;>
      simp [phase, gammaE, Dirac.gammaLower_eq]
  have h (a : Fin 3) (u : Fin 4) : (-(sdRestSpinSum * (Dirac.gammaLower u * Dirac.gamma a.succ -
      Dirac.gamma a.succ * Dirac.gammaLower u) * sdRestSpinSum) *
        ((y : ℂ) • phase u • N u a.succ)).trace =
      (y : ℂ)⁻¹ * (N u a.succ * pauliE y u a.succ).trace := by
    have ha : gammaE a.succ = Dirac.gamma a.succ := by simp [gammaE, Fin.succ_ne_zero]
    rw [pauliE, numE_restE, ← hl u, ha, Matrix.trace_mul_comm (N u a.succ)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.neg_mul, Matrix.trace_neg]
    rw [← neg_sub (Dirac.gamma a.succ * _), Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.trace_neg]
    field_simp
  simp only [seCovPauliValue, h, Matrix.trace_zero, add_zero, mul_zero,
    Finset.sum_const_zero, sub_zero, Fin.sum_univ_succ (n := 3) (f := fun ρ => Matrix.trace _),
    pauliE_time, zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  field_simp

/-! ### The transfer -/

theorem realE_restMomentum (y : ℝ) : realE (restMomentum y) = restE y := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [realE, toE, restMomentum, restE]
  · change ((restMomentum y j.succ : ℝ) : ℂ) = restE y j.succ
    fin_cases j <;> simp [restMomentum, restE]

theorem realE_axis (t : ℝ) (a : Fin 3) : realE (t • axis a) = castE (t • Pi.single a.succ 1) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [realE, toE, castE, axis, (Fin.succ_ne_zero a).symm]
  · simp [realE, toE, castE, axis]

theorem realE_transfer (y t : ℝ) (a : Fin 3) :
    realE (restMomentum y + (t / 2) • axis a) - realE (restMomentum y - (t / 2) • axis a) =
      castE (t • Pi.single a.succ 1) := by
  rw [← realE_axis]
  change realHom _ - realHom _ = realHom _
  rw [← map_sub]
  congr 1
  rw [add_sub_sub_cancel, ← add_smul, add_halves]

/-- **The projection of a loop times a line.** The loop `R x u` depends only on the momentum
transfer, `R' x u ρ` is its derivative in the component `ρ` of the transfer. The first sum has the
derivative on the loop and the line at rest. In the second sum the loop is at zero transfer. -/
theorem linkProj_transfer {X : Type*} [Fintype X] {y : ℝ} (hy : y ≠ 0)
    {R : X → Fin 4 → (Fin 4 → ℂ) → ℂ} {R' : X → Fin 4 → Fin 4 → ℂ}
    {G : X → (Fin 4 → ℝ) → (Fin 4 → ℝ) → Mat}
    (hR : ∀ x u ρ, HasDerivAt (fun t : ℝ => R x u (castE (t • Pi.single ρ 1))) (R' x u ρ) 0)
    (hG : ∀ x (a : Fin 3) i j, DifferentiableAt ℝ (fun t : ℝ =>
      G x (restMomentum y + (t / 2) • axis a) (restMomentum y - (t / 2) • axis a) i j) 0) :
    linkProj y (fun p' p u => phase u • ∑ x, R x u (realE p' - realE p) • G x p' p) =
      1 / (48 * y) * ∑ x, ∑ u, ∑ ρ, R' x u ρ *
          (G x (restMomentum y) (restMomentum y) * pauliE y u ρ).trace +
        ∑ x, ∑ u, R x u 0 *
          linkProj y (fun p' p v => if v = u then phase u • G x p' p else 0) := by
  classical
  set P := restMomentum y with hP
  let N (u ρ : Fin 4) : Mat := ∑ x, R' x u ρ • G x P P
  let A₀ (x : X) (u : Fin 4) : VertexFun := fun p' p v => if v = u then phase u • G x p' p else 0
  have hR0 (x u) (ρ : Fin 4) : R x u (castE ((0 : ℝ) • Pi.single ρ 1)) = R x u 0 := by
    congr 1; funext μ; simp [castE]
  let V : ProjIx → ℂ := Sum.elim (fun _ => 0)
    fun k => ((y : ℂ) • phase k.2.1 • N k.2.1 k.1.succ) k.2.2.1 k.2.2.2
  have hV : seLin V = 1 / (48 * y) * ∑ x, ∑ u, ∑ ρ, R' x u ρ *
      (G x P P * pauliE y u ρ).trace := by
    refine (seCovPauliValue_transfer hy N).trans ?_
    congr 1
    simp only [N, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.sum_comm
  have key : jet y (fun p' p u => phase u • ∑ x, R x u (realE p' - realE p) • G x p' p) =
      V + ∑ x, ∑ u, R x u 0 • jet y (A₀ x u) := by
    funext k
    rcases k with ⟨u, i, j⟩ | ⟨a, u, i, j⟩
    · change (phase u • ∑ x, R x u (realE P - realE P) • G x P P) i j =
        0 + (∑ x, ∑ v, R x v 0 • jet y (A₀ x v)) (.inl (u, i, j))
      have h (x : X) (v : Fin 4) : jet y (A₀ x v) (.inl (u, i, j)) =
          if u = v then phase v * G x P P i j else 0 := by
        change (if u = v then phase v • G x P P else 0 : Mat) i j = _
        split_ifs <;> simp
      simp only [Finset.sum_apply, Pi.smul_apply, h, sub_self, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply, Matrix.sum_apply,
        zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    · have hg (x : X) := (hG x a i j).hasDerivAt
      set g' : X → ℂ := fun x => deriv (fun t : ℝ =>
        G x (P + (t / 2) • axis a) (P - (t / 2) • axis a) i j) 0 with hg'
      have h (x : X) (v : Fin 4) : jet y (A₀ x v) (.inr (a, u, i, j)) =
          if u = v then y * (phase v * g' x) else 0 := by
        change (y : ℂ) * deriv (fun t : ℝ => (if u = v then
          phase v • G x (P + (t / 2) • axis a) (P - (t / 2) • axis a) else 0 : Mat) i j) 0 = _
        split_ifs with huv
        · simp only [Matrix.smul_apply, smul_eq_mul]
          rw [((hg x).const_mul (phase v)).deriv]
        · simp
      have hd : HasDerivAt (fun t : ℝ => (phase u • ∑ x, R x u
          (realE (P + (t / 2) • axis a) - realE (P - (t / 2) • axis a)) •
            G x (P + (t / 2) • axis a) (P - (t / 2) • axis a)) i j)
          (phase u * ∑ x, (R' x u a.succ * G x P P i j + R x u 0 * g' x)) 0 := by
        simp only [hP, realE_transfer, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        refine (HasDerivAt.fun_sum fun x _ => ?_).const_mul _
        have h1 := (hR x u a.succ).mul (hg x)
        simp only [zero_div, zero_smul, add_zero, sub_zero] at h1
        exact h1
      change (y : ℂ) * deriv _ 0 = ((y : ℂ) • phase u • N u a.succ) i j +
        (∑ x, ∑ v, R x v 0 • jet y (A₀ x v)) (.inr (a, u, i, j))
      refine (congrArg _ hd.deriv).trans ?_
      simp only [Finset.sum_apply, Pi.smul_apply, h, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply, Matrix.sum_apply, N,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
  rw [linkProj_jet, key, map_add, hV, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, ← linkProj_jet]
  rfl

/-! ### The derivative of the loop -/

open scoped Matrix.Norms.Operator in
theorem hasDerivAt_ringProd {n : ℕ} (N : Fin n → Mat) {S : ℝ → Fin n → Mat} {S' : Fin n → Mat}
    (h : ∀ j, HasDerivAt (fun t => S t j) (S' j) 0) :
    HasDerivAt (fun t => ringProd N (S t))
      (∑ s, ringProd N (Function.update (S 0) s (S' s))) 0 := by
  induction n with
  | zero =>
    simp only [ringProd, List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact hasDerivAt_const (0 : ℝ) (1 : Mat)
  | succ n ih =>
    have e (T : Fin (n + 1) → Mat) : ringProd N T =
        N 0 * T 0 * ringProd (fun j => N j.succ) fun j => T j.succ := by
      simp only [ringProd, List.ofFn_succ, List.prod_cons]
    simp only [e]
    refine (((h 0).const_mul (N 0)).mul (ih (fun j => N j.succ) fun j => h j.succ)).congr_deriv ?_
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Function.update_of_ne (Fin.succ_ne_zero s).symm]
    congr 2
    funext j
    by_cases hj : j = s
    · subst hj; simp
    · simp [Function.update_of_ne, hj]

theorem ringProd_update_smul {n : ℕ} (N S : Fin n → Mat) (s : Fin n) (c : ℂ) (T : Mat) :
    ringProd N (Function.update S s (c • T)) = c • ringProd N (Function.update S s T) := by
  have h := ringProd_smul_smul (fun j => if j = s then c else 1) 1 N (Function.update S s T)
  simp only [one_smul, one_pow, mul_one, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h, ringProd, ringProd]
  congr 2
  funext j
  by_cases hj : j = s
  · subst hj; simp
  · simp [Function.update_of_ne, hj]

theorem sqC_castE_sqE (k : E4) : sqC (castE k) = (sqE k : ℂ) := by simp [sqC, castE, sqE]

theorem sqE_nonneg' (k : E4) : 0 ≤ sqE k := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem massAt_one : massAt 1 0 = 1 := by simp [massAt]

theorem propAt_one (k : E4) : propAt 1 (massAt 1 0) (castE k) = propE k := by
  rw [propAt, propE, sqC_castE_sqE, massAt_one, ofReal_add, ofReal_one]

open scoped Matrix.Norms.Operator in
/-- The derivative of a propagator of mass `1` doubles it. -/
theorem hasDerivAt_propAt (k : E4) (c : ℂ) (ρ : Fin 4) :
    HasDerivAt (fun t : ℝ => propAt 1 (massAt 1 0) (castE k + c • castE (t • Pi.single ρ 1)))
      (-(c • (propE k * gammaE ρ * propE k))) 0 := by
  have h1 : sqC (restE 1 - castE k) + 2 * I * (restE 1 - castE k) 0 = ((sqE k + 1 : ℝ) : ℂ) := by
    rw [ofReal_add, ← sqC_castE_sqE]
    simp only [sqC, Fin.sum_univ_four, Pi.sub_apply, restE]
    simp
    linear_combination -I_sq
  have h2 : InnerLight.electron (restE 1 - castE k) = propE k := by
    rw [InnerLight.electron, h1, sub_sub_cancel, propE]
  have h := hasDerivAt_electronAt (z := restE 1 - castE k)
    (by rw [h1]; exact ofReal_ne_zero.2 (by have := sqE_nonneg' k; positivity)) c ρ
  rw [h2] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [electronAt, sub_sub_cancel, propAt, massAt_one]

open scoped Matrix.Norms.Operator in
/-- **The derivative of the loop of a graph** in the momentum transfer, at zero, is `softRing`. -/
theorem hasDerivAt_ringE (H : Host) (ℓ : Fin H.l → E4) (d : Fin H.b → Fin 4) (u ρ : Fin 4) :
    HasDerivAt (fun t : ℝ => ringE H 1 (massAt 1 0) (castE (t • Pi.single ρ 1))
      (fun j => castE (ℓ j)) d u) (softRing H ℓ d u ρ) 0 := by
  have hm (j : Fin (H.c + 1)) (Δ : Fin 4 → ℂ) : formE Δ 0 (fun j => castE (ℓ j)) (H.ring j) =
      castE (lineE H ℓ j) + ((H.ring j (.inr true) : ℤ) : ℂ) • Δ := by
    have h0 : castE 0 = 0 := by funext μ; simp [castE]
    rw [lineE, castE_realize, h0, formE_apply, formE_apply]
    simp only [smul_zero, zero_add, add_zero, Int.cast_smul_eq_zsmul]
  have h := hasDerivAt_ringProd (fun j => siteE u d (H.ringRule j)) fun j =>
    hasDerivAt_propAt (lineE H ℓ j) ((H.ring j (.inr true) : ℤ) : ℂ) ρ
  have hT := (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 4) ℝ ℂ)).hasFDerivAt
    (x := ringProd (fun j => siteE u d (H.ringRule j)) fun j => propAt 1 (massAt 1 0)
      (castE (lineE H ℓ j) + ((H.ring j (.inr true) : ℤ) : ℂ) • castE ((0 : ℝ) • Pi.single ρ 1)))
  have h' := hT.comp_hasDerivAt (0 : ℝ) h
  simp only [ringE, hm]
  refine h'.congr_deriv ?_
  have h0 : castE ((0 : ℝ) • Pi.single (M := fun _ => ℝ) ρ 1) = 0 := by funext μ; simp [castE]
  change trace (∑ s, ringProd _ _) = _
  rw [Matrix.trace_sum, softRing]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← neg_smul, ringProd_update_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  · push_cast; rfl
  · congr 2
    funext j
    simp only [h0, smul_zero, add_zero, propAt_one, Function.update_apply]
    split_ifs with hj
    · rw [hj]
    · rfl

/-- The loop at zero transfer. -/
theorem ringE_zero (H : Host) (ℓ : Fin H.l → E4) (d : Fin H.b → Fin 4) (u : Fin 4) :
    ringE H 1 (massAt 1 0) 0 (fun j => castE (ℓ j)) d u = restRing H ℓ d u := by
  have h0 : castE 0 = 0 := by funext μ; simp [castE]
  rw [ringE, restRing]
  congr 2
  funext j
  rw [← propAt_one, lineE, castE_realize, h0]

/-! ### The open line at rest -/

theorem den_restE (y : ℝ) (k : E4) :
    sqC (restE y - castE k) + massAt y 0 = electronDen y k := by
  simp only [electronDen, sqC, sqE, castE, Fin.sum_univ_four, Pi.sub_apply, restE, massAt]
  simp
  linear_combination ((y : ℂ) ^ 2) * I_sq

theorem electronDen_ne {k : E4} (hk : k ≠ 0) (y : ℝ) : electronDen y k ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
  have h : 0 < sqE k := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j, Finset.mem_univ j, by have : k j ≠ 0 := hj; positivity⟩
  intro h'
  have := congrArg re h'
  simp [electronDen] at this
  exact h.ne' this

/-- **The open line at rest with the projector** is `electronLine`. -/
theorem trace_openE (y : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (openE y (massAt y 0) (restE y) (castE k₁) (castE k₃) a * pauliE y u ρ).trace =
      electronLine y k₁ k₃ a u ρ := by
  rw [openE, propAt, propAt, den_restE, den_restE, electronLine]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-! ### Differentiability at rest -/

theorem photonAt_castE {μ Λ : ℝ} (k : E4) : photonAt μ Λ 0 (sqC (castE k)) =
    (photonE μ Λ (sqE k) : ℂ) := by
  rw [photonAt, photonE, sqC_castE_sqE]
  push_cast
  simp [one_div]

theorem differentiableAt_sqC {f : ℝ → Fin 4 → ℂ} (hf : DifferentiableAt ℝ f 0) :
    DifferentiableAt ℝ (fun t => sqC (f t)) 0 :=
  DifferentiableAt.fun_sum fun μ _ => ((differentiableAt_pi.1 hf) μ).pow 2

theorem differentiableAt_photonAt {μ Λ : ℝ} {f : ℝ → Fin 4 → ℂ}
    (hf : DifferentiableAt ℝ f 0) (h : sqC (f 0) + massAt μ 0 ≠ 0)
    (h' : sqC (f 0) + massAt Λ 0 ≠ 0) :
    DifferentiableAt ℝ (fun t => photonAt μ Λ 0 (sqC (f t))) 0 :=
  (((differentiableAt_sqC hf).add_const _).fun_inv h).sub
    (((differentiableAt_sqC hf).add_const _).fun_inv h')

open scoped Matrix.Norms.Operator in
theorem differentiableAt_propAt {M : ℝ} {s : ℂ} {f : ℝ → Fin 4 → ℂ}
    (hf : DifferentiableAt ℝ f 0) (h : sqC (f 0) + s ≠ 0) :
    DifferentiableAt ℝ (fun t => propAt M s (f t)) 0 := by
  have h1 : DifferentiableAt ℝ (fun t => numE M (f t)) 0 :=
    (DifferentiableAt.fun_sum fun μ _ =>
      ((differentiableAt_pi.1 hf) μ).smul_const (gammaE μ)).const_sub _
  exact (((differentiableAt_sqC hf).add_const s).fun_inv h).fun_smul h1

private theorem differentiableAt_curve (y : ℝ) (k : E4) (a : Fin 3) : DifferentiableAt ℝ
    (fun t : ℝ => realE (restMomentum y + (t / 2) • axis a) - castE k) 0 := by
  refine differentiableAt_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ <;>
    simp only [realE, toE, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero,
      Fin.cons_succ, ofReal_add, ofReal_mul, ofReal_div] <;>
    fun_prop

open scoped Matrix.Norms.Operator in
private theorem differentiableAt_openE (y : ℝ) {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0)
    (a : Fin 3 → Fin 4) (b : Fin 3) : DifferentiableAt ℝ (fun t : ℝ =>
      openE y (massAt y 0) (realE (restMomentum y + (t / 2) • axis b)) (castE k₁)
        (castE k₃) a) 0 := by
  have h {k : E4} (hk : k ≠ 0) := differentiableAt_propAt (M := y) (s := massAt y 0)
    (differentiableAt_curve y k b) (by
      simp only [zero_div, zero_smul, add_zero, realE_restMomentum, den_restE]
      exact electronDen_ne hk y)
  exact ((((h h₁).const_mul (gammaE (a 0))).mul_const (gammaE (a 1))).mul (h h₃)).mul_const
    (gammaE (a 2))

open scoped Matrix.Norms.Operator in
theorem differentiableAt_smul_entry {c : ℝ → ℂ} {A : ℝ → Mat}
    (hc : DifferentiableAt ℝ c 0) (hA : DifferentiableAt ℝ A 0) (i j : Fin 4) :
    DifferentiableAt ℝ (fun t => (c t • A t) i j) 0 :=
  hc.mul ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).differentiableAt.comp
    (0 : ℝ) hA)

theorem den_photon {μ : ℝ} (hμ : 0 < μ) (k : E4) : sqC (castE k) + massAt μ 0 ≠ 0 := by
  have h : sqC (castE k) + massAt μ 0 = ((sqE k + μ ^ 2 : ℝ) : ℂ) := by
    rw [sqC_castE_sqE, massAt]; push_cast; ring
  rw [h]
  exact ofReal_ne_zero.2 (by have := sqE_nonneg' k; positivity)

private theorem differentiableAt_lightE {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : 0 < Λ) (y : ℝ)
    (k₁ k₃ : E4) (b : Fin 3) : DifferentiableAt ℝ (fun t : ℝ => lightE μ Λ 0
      (realE (restMomentum y + (t / 2) • axis b) - realE (restMomentum y - (t / 2) • axis b))
      (castE k₁) (castE k₃)) 0 := by
  simp only [realE_transfer, lightE]
  have hf : DifferentiableAt ℝ (fun t : ℝ =>
      castE (t • Pi.single (M := fun _ => ℝ) b.succ 1) - castE k₃) 0 := by
    refine differentiableAt_pi.2 fun μ => ?_
    simp only [castE, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofReal_mul]
    fun_prop
  have h0 : castE ((0 : ℝ) • Pi.single (M := fun _ => ℝ) b.succ 1) - castE k₃ = castE (-k₃) := by
    funext μ; simp [castE]
  exact (differentiableAt_photonAt hf (by rw [h0]; exact den_photon hμ _)
    (by rw [h0]; exact den_photon hΛ _)).const_mul _

/-! ### The projection -/

/-- The factor of the loop at zero transfer: the projection of the photons and the open line with
the derivative on them. It does not contain the loop. -/
noncomputable def openProj (y μ Λ : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u : Fin 4) : ℂ :=
  linkProj y fun p' p v => if v = u then phase u •
    lightE μ Λ 0 (realE p' - realE p) (castE k₁) (castE k₃) •
      openE y (massAt y 0) (realE p') (castE k₁) (castE k₃) a else 0

/-- The three photons between the loop and the open line at rest. -/
noncomputable def photonsE (μ Λ : ℝ) (k₁ k₃ : E4) : ℝ :=
  photonE μ Λ (sqE k₁) * photonE μ Λ (sqE (k₃ - k₁)) * photonE μ Λ (sqE k₃)

theorem lightE_zero (μ Λ : ℝ) (k₁ k₃ : E4) :
    lightE μ Λ 0 0 (castE k₁) (castE k₃) = (photonsE μ Λ k₁ k₃ : ℂ) := by
  have h1 : castE k₃ - castE k₁ = castE (k₃ - k₁) := by funext μ; simp [castE]
  have h2 : 0 - castE k₃ = castE (-k₃) := by funext μ; simp [castE]
  have h3 : sqE (-k₃) = sqE k₃ := by simp [sqE]
  rw [lightE, h1, h2, photonAt_castE, photonAt_castE, photonAt_castE, h3, photonsE]
  push_cast
  ring

/-- **The projection of a loop with the photons and the open line of IV(b)**, in units of the mass
of the loop. `R a u` is the loop, which depends only on the transfer, and `R' a u ρ` its
derivative. -/
theorem linkProj_openE {y μ Λ : ℝ} (hy : 0 < y) (hμ : 0 < μ) (hΛ : 0 < Λ) {k₁ k₃ : E4}
    (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) {R : (Fin 3 → Fin 4) → Fin 4 → (Fin 4 → ℂ) → ℂ}
    {R' : SoftTensor}
    (hR : ∀ a u ρ, HasDerivAt (fun t : ℝ => R a u (castE (t • Pi.single ρ 1))) (R' a u ρ) 0) :
    linkProj y (fun p' p u => phase u • ∑ a, R a u (realE p' - realE p) •
      lightE μ Λ 0 (realE p' - realE p) (castE k₁) (castE k₃) •
        openE y (massAt y 0) (realE p') (castE k₁) (castE k₃) a) =
      1 / (48 * y) * (photonsE μ Λ k₁ k₃ * ∑ a, ∑ u, ∑ ρ, electronLine y k₁ k₃ a u ρ * R' a u ρ) +
        ∑ a, ∑ u, R a u 0 * openProj y μ Λ k₁ k₃ a u := by
  refine (linkProj_transfer hy.ne' (G := fun a p' p =>
    lightE μ Λ 0 (realE p' - realE p) (castE k₁) (castE k₃) •
      openE y (massAt y 0) (realE p') (castE k₁) (castE k₃) a) hR fun a b i j => ?_).trans ?_
  · exact differentiableAt_smul_entry (differentiableAt_lightE hμ hΛ y k₁ k₃ b)
      (differentiableAt_openE y h₁ h₃ a b) i j
  · congr 1
    congr 1
    simp only [Finset.mul_sum, sub_self, lightE_zero, realE_restMomentum, Matrix.smul_mul,
      Matrix.trace_smul, trace_openE, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => by ring

end QED.FourLoop.LoopB

end
