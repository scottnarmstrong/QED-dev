/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardLoop
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The shares of the longitudinal photon

The graphs with one longitudinal photon are integrated over its momentum `turn e z`, on the rotated
contour at `ε = 0`, with a photon function `h`. For the renormalized photon
`h = -photC ^ 2 * transC`. The class of functions is `Longitudinal`; `H = ∫ h`.

The results say that the longitudinal photon changes the counterterms of level one by `-H (1, 1, 1)`
and those of level two by `-H (d₁, d₂, d_m)` with the coefficients of level zero, in units of
the constant `e ^ 2 / (i (2 π) ^ 4)`:
* `long_self_zero`, `long_self_one`: with these shares the self-energy with no and with one other
  photon has the inverse propagator, or the one-loop self-energy, on both sides;
* `long_self_zero_small`, `long_self_one_small`: hence between the spinors at rest it has a double
  zero at the shell, so its value and its slope vanish (`double_zero`);
* `long_vertex_zero`, `long_vertex_one`: between spinors on the shell the vertex graphs give `H`
  times the vertex, for any momentum transfer. So the same shares fulfil the charge condition.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology QED.ChainProof.RepsIntBB

namespace QED.FourLoop.SetThree.Ward

/-- The functions of a longitudinal photon with the energy offset `e`. -/
structure Longitudinal (h : Pt → ℂ) (e : ℝ) : Prop where
  meas : AEStronglyMeasurable h
  moment : Integrable fun z => ‖h z‖ * (1 + ‖z‖)
  odd : ∀ μ, ∫ z, h z * turn e z μ = 0

namespace Longitudinal
variable {h : Pt → ℂ} {e : ℝ}

theorem norm_integrable (L : Longitudinal h e) : Integrable fun z => ‖h z‖ :=
  L.moment.mono' L.meas.norm (.of_forall fun z => by
    rw [norm_norm]; nlinarith [norm_nonneg (h z), norm_nonneg z,
      mul_nonneg (norm_nonneg (h z)) (norm_nonneg z)])

theorem integrable (L : Longitudinal h e) : Integrable h :=
  (integrable_norm_iff L.meas).mp L.norm_integrable

theorem moment_aux (hm : AEStronglyMeasurable h) (hi : Integrable fun z => ‖h z‖ * (1 + ‖z‖))
    (μ : Fin 4) : Integrable fun z => h z * turn e z μ := by
  refine (hi.const_mul (1 + |e|)).mono' (hm.mul
    ((continuous_apply μ).comp (continuous_turn e)).aestronglyMeasurable) (.of_forall fun z => ?_)
  have hx (ν : Fin 4) : ‖(z ν : ℂ)‖ ≤ ‖z‖ := by rw [norm_real]; exact norm_le_pi_norm z ν
  have hz : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have ht : ‖turn e z μ‖ ≤ (1 + |e|) * (1 + ‖z‖) := by
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp only [turn, Fin.cons_zero]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real e, Real.norm_eq_abs]
      nlinarith [hx 0, abs_nonneg e, mul_nonneg (abs_nonneg e) hz]
    · simp only [turn, Fin.cons_succ]
      refine (hx _).trans ?_
      nlinarith [abs_nonneg e, mul_nonneg (abs_nonneg e) hz]
  rw [norm_mul]
  calc _ ≤ ‖h z‖ * ((1 + |e|) * (1 + ‖z‖)) := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = _ := by ring

theorem moment_integrable (L : Longitudinal h e) (μ : Fin 4) :
    Integrable fun z => h z * turn e z μ := moment_aux L.meas L.moment μ

/-- A bounded matrix function times the photon function. -/
theorem matIntegrable (L : Longitudinal h e) {F : Pt → Mat}
    (hF : ∀ i j, AEStronglyMeasurable fun z => F z i j) {C : ℝ} (hC : ∀ z i j, ‖F z i j‖ ≤ C) :
    MatIntegrable volume fun z => h z • F z := fun i j =>
  (L.norm_integrable.mul_const C).mono' (L.meas.mul (hF i j)) (.of_forall fun z => by
    change ‖h z * F z i j‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC z i j) (norm_nonneg _))

theorem matInt_bound (L : Longitudinal h e) {F : Pt → Mat} {C : ℝ}
    (hC : ∀ z i j, ‖F z i j‖ ≤ C) (i j : Fin 4) :
    ‖matInt volume (fun z => h z • F z) i j‖ ≤ (∫ z, ‖h z‖) * C := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (L.norm_integrable.mul_const C) (.of_forall fun z => ?_)
  change ‖h z * F z i j‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC z i j) (norm_nonneg _)

/-- **An expression linear in the momentum integrates to zero.** -/
theorem linear (L : Longitudinal h e) (G : Fin 4 → Mat) :
    MatIntegrable volume (fun z => h z • ∑ μ, turn e z μ • G μ) ∧
      matInt volume (fun z => h z • ∑ μ, turn e z μ • G μ) = 0 := by
  have eq : (fun z => h z • ∑ μ, turn e z μ • G μ) =
      fun z => ∑ μ, (h z * turn e z μ) • G μ := by
    funext z; rw [Finset.smul_sum]; simp only [smul_smul]
  have hi (μ : Fin 4) := MatIntegrable.smul_const (L.moment_integrable μ) (G μ)
  rw [eq]
  refine ⟨MatIntegrable.sum fun μ _ => hi μ, Matrix.ext fun i j => ?_⟩
  simp only [matInt, Matrix.of_apply, Matrix.sum_apply]
  rw [integral_finsetSum _ fun μ _ => hi μ i j]
  refine Finset.sum_eq_zero fun μ _ => ?_
  change ∫ z, h z * turn e z μ * G μ i j = 0
  rw [integral_mul_const, L.odd μ, zero_mul]

end Longitudinal

/-! ### The propagator with the longitudinal photon -/

theorem norm_mul_le_four {A B : Mat} {a b : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b)
    (i j : Fin 4) : ‖(A * B) i j‖ ≤ 4 * (a * b) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hA 0 0)
  rw [Matrix.mul_apply]
  have h (s : Fin 4) : ‖A i s * B s j‖ ≤ a * b := by
    rw [norm_mul]; exact mul_le_mul (hA i s) (hB s j) (norm_nonneg _) ha
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => h s).trans (le_of_eq ?_))
  simp

section Integrals
variable {ι : Type*} [Fintype ι] (X : Loop₁ ι) {b b' e : ℝ} {h : Pt → ℂ}

/-- The propagator integrated with the photon function. -/
noncomputable def lineInt (h : Pt → ℂ) (e : ℝ) (p : Fin 4 → ℂ) : Mat :=
  matInt volume fun z => h z • epC X.m 0 (p + turn e z)

/-- The propagator with a one-loop self-energy, integrated with the photon function. -/
noncomputable def chainInt (h : Pt → ℂ) (e : ℝ) (p : Fin 4 → ℂ) : Mat :=
  matInt volume fun z => h z • (epC X.m 0 (p + turn e z) * X.selfOne (p + turn e z) *
    epC X.m 0 (p + turn e z))

/-- The bounds of the propagator and of the chain, uniform in the external momentum. -/
theorem line_bounds : ∃ C, 0 ≤ C ∧
    (∀ b, |b| ≤ X.b₀ → ∀ (x : Pt) (i j : Fin 4), ‖epC X.m 0 (turn b x) i j‖ ≤ C) ∧
    ∀ b, |b| ≤ X.b₀ → |b + X.d| ≤ X.b₀ → ∀ (x : Pt) (i j : Fin 4),
      ‖(epC X.m 0 (turn b x) * X.selfOne (turn b x) * epC X.m 0 (turn b x)) i j‖ ≤ C := by
  obtain ⟨C, hC, h1⟩ := epC_decay X.nonneg X.lt
  obtain ⟨C', hC', h2⟩ := X.selfOne_growth
  have h3 : ∀ b, |b| ≤ X.b₀ → ∀ (x : Pt) (i j : Fin 4), ‖epC X.m 0 (turn b x) i j‖ ≤ C :=
    fun b hb x i j => (h1 b hb x i j).trans (mul_le_of_le_one_right hC
      (inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])))
  refine ⟨C + 4 * (4 * (C * C') * C), by positivity,
    fun b hb x i j => (h3 b hb x i j).trans (le_add_of_nonneg_right (by positivity)),
    fun b hb hb' x i j => le_trans ?_ (le_add_of_nonneg_left hC)⟩
  refine norm_mul_le_four (fun i j => ?_) (h3 b hb x) i j
  refine (norm_mul_le_four (h1 b hb x) (h2 b hb hb' x) i j).trans (le_of_eq ?_)
  have : (1 + ‖x‖) ≠ 0 := by positivity
  field_simp

variable {X}

omit [Fintype ι] in
theorem measurable_line (hb : |b| ≤ X.b₀) (i j : Fin 4) :
    AEStronglyMeasurable fun x : Pt => epC X.m 0 (turn b x) i j :=
  ((continuous_epC_turn X.nonneg X.lt hb).matrix_elem i j).aestronglyMeasurable

theorem measurable_chain (hb : |b| ≤ X.b₀) (hb' : |b + X.d| ≤ X.b₀) (i j : Fin 4) :
    AEStronglyMeasurable fun x : Pt =>
      (epC X.m 0 (turn b x) * X.selfOne (turn b x) * epC X.m 0 (turn b x)) i j := by
  simp only [Matrix.mul_apply]
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => ?_
  refine AEStronglyMeasurable.mul ?_ (measurable_line hb s j)
  exact Finset.aestronglyMeasurable_fun_sum _ fun t _ =>
    (measurable_line hb i t).mul (Loop₁.selfOne_measurable hb' t s)

theorem line_integrable (L : Longitudinal h e) (hb : |b + e| ≤ X.b₀) (x : Pt) :
    MatIntegrable volume fun z => h z • epC X.m 0 (turn b x + turn e z) := by
  obtain ⟨C, -, h1, -⟩ := line_bounds X
  simp only [turn_add]
  refine L.matIntegrable (fun i j => ?_) fun z i j => h1 _ hb _ i j
  exact (((continuous_epC_turn X.nonneg X.lt hb).comp
    (continuous_const.add continuous_id)).matrix_elem i j).aestronglyMeasurable

theorem chain_integrable (L : Longitudinal h e) (hb : X.Offsets b e) (x : Pt) :
    MatIntegrable volume fun z => h z • (epC X.m 0 (turn b x + turn e z) *
      X.selfOne (turn b x + turn e z) * epC X.m 0 (turn b x + turn e z)) := by
  obtain ⟨C, -, -, h2⟩ := line_bounds X
  simp only [turn_add]
  refine L.matIntegrable (fun i j => ?_) fun z i j => h2 _ hb.one hb.both _ i j
  exact (measurable_chain hb.one hb.both i j).comp_quasiMeasurePreserving
    (measurePreserving_add_left volume x).quasiMeasurePreserving

/-! ### The self-energy -/

/-- **No other photon.** The self-energy with a longitudinal photon and the share `-H (1, 1, 1)`. -/
theorem long_self_zero (L : Longitudinal h e) (hb : |b + e| ≤ X.b₀) (x : Pt) :
    matInt volume (fun z => h z •
        (slashC (turn e z) * epC X.m 0 (turn b x + turn e z) * slashC (turn e z))) =
      inv X.m (turn b x) * lineInt X h e (turn b x) * inv X.m (turn b x) -
        (∫ z, h z) • inv X.m (turn b x) := by
  have hL := L.linear fun μ => slashC (unit μ)
  simp only [← slashC_expand] at hL
  have i1 := (line_integrable L hb x).mul (inv X.m (turn b x)) (inv X.m (turn b x))
  have i2 := MatIntegrable.smul_const L.integrable (inv X.m (turn b x))
  have eq : (fun z => h z •
      (slashC (turn e z) * epC X.m 0 (turn b x + turn e z) * slashC (turn e z))) =
      fun z => inv X.m (turn b x) * (h z • epC X.m 0 (turn b x + turn e z)) * inv X.m (turn b x) -
        h z • inv X.m (turn b x) + h z • slashC (turn e z) := by
    funext z
    have hs : Inverse (epC X.m 0 (turn b x + turn e z)) (inv X.m (turn b x + turn e z)) := by
      refine inverse_epC ?_
      rw [turn_add]; exact den_turn_ne X.nonneg X.lt hb _
    have hk := slashC_eq X.m (turn b x) (turn e z)
    generalize epC X.m 0 (turn b x + turn e z) = s at *
    generalize inv X.m (turn b x + turn e z) = t at *
    generalize inv X.m (turn b x) = a at *
    have e1 : slashC (turn e z) * s * slashC (turn e z) = a * s * a - a + slashC (turn e z) := by
      rw [hk, sub_mul, hs.2, sub_mul, one_mul, mul_sub, mul_assoc a s t, hs.1, mul_one]
      abel
    rw [e1, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc]
  rw [eq, matInt_add (i1.sub i2) hL.1, hL.2, matInt_sub i1 i2, matInt_mul (line_integrable L hb x),
    matInt_smul_const, add_zero]
  rfl

/-- **One other photon.** The self-energy graphs with a longitudinal photon are `H` times the
one-loop self-energy, which the shares cancel, and terms with the inverse propagator or the one-loop
self-energy on both sides. -/
theorem long_self_one (L : Longitudinal h e) (hb : X.Offsets b e) (x : Pt) :
    matInt volume (fun z => h z • X.selfGraphs (turn e z) (turn b x)) =
      (∫ z, h z) • X.selfOne (turn b x) +
        (inv X.m (turn b x) * chainInt X h e (turn b x) * inv X.m (turn b x) -
          inv X.m (turn b x) * lineInt X h e (turn b x) * X.selfOne (turn b x) -
          X.selfOne (turn b x) * lineInt X h e (turn b x) * inv X.m (turn b x)) := by
  have hL := L.linear fun μ => X.selfZero (unit μ) (turn b x)
  simp only [← Loop₁.selfZero_linear hb.loop x] at hL
  have j0 := line_integrable L hb.one x
  have j1 := chain_integrable L hb x
  set a := inv X.m (turn b x)
  set σ := X.selfOne (turn b x)
  have i1 := j1.mul a a
  have i2 := j0.mul a σ
  have i3 := j0.mul σ a
  have i4 := MatIntegrable.smul_const L.integrable σ
  have eq : (fun z => h z • X.selfGraphs (turn e z) (turn b x)) = fun z =>
      a * (h z • (epC X.m 0 (turn b x + turn e z) * X.selfOne (turn b x + turn e z) *
        epC X.m 0 (turn b x + turn e z))) * a -
      a * (h z • epC X.m 0 (turn b x + turn e z)) * σ -
      σ * (h z • epC X.m 0 (turn b x + turn e z)) * a + h z • σ +
      h z • X.selfZero (turn e z) (turn b x) := by
    funext z
    rw [Loop₁.selfGraphs_eq hb x z]
    simp only [onWord, Loop₁.side, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rfl
  rw [eq, matInt_add (((i1.sub i2).sub i3).add i4) hL.1, hL.2, matInt_add ((i1.sub i2).sub i3) i4,
    matInt_sub (i1.sub i2) i3, matInt_sub i1 i2, matInt_mul j1, matInt_mul j0, matInt_mul j0,
    matInt_smul_const, add_zero, add_comm]
  rfl

/-! ### The vertex -/

omit [Fintype ι] in
/-- **No other photon.** Between spinors on the shell the vertex graph with a longitudinal photon is
`H V`. -/
theorem long_vertex_zero (h : Pt → ℂ) (hb' : |b' + e| ≤ X.b₀) (hb : |b + e| ≤ X.b₀)
    (x' x : Pt) (V : Mat) {w u : Mat} (hw : w * inv X.m (turn b' x') = 0)
    (hu : inv X.m (turn b x) * u = 0) :
    matInt volume (fun z => h z • (w * (slashC (turn e z) * epC X.m 0 (turn b' x' + turn e z) * V *
        epC X.m 0 (turn b x + turn e z) * slashC (turn e z)) * u)) =
      (∫ z, h z) • (w * V * u) := by
  rw [← matInt_smul_const]
  congr 1
  funext z
  congr 1
  have hs : Inverse (epC X.m 0 (turn b x + turn e z)) (inv X.m (turn b x + turn e z)) :=
    inverse_epC (by rw [turn_add]; exact den_turn_ne X.nonneg X.lt hb _)
  have hs' : Inverse (epC X.m 0 (turn b' x' + turn e z)) (inv X.m (turn b' x' + turn e z)) :=
    inverse_epC (by rw [turn_add]; exact den_turn_ne X.nonneg X.lt hb' _)
  have h1 : w * (slashC (turn e z) * epC X.m 0 (turn b' x' + turn e z)) = w := by
    rw [slashC_eq X.m (turn b' x') (turn e z), sub_mul, hs'.2, mul_sub, mul_one, ← mul_assoc, hw,
      zero_mul, sub_zero]
  have h2 : epC X.m 0 (turn b x + turn e z) * slashC (turn e z) * u = u := by
    rw [slashC_eq X.m (turn b x) (turn e z), mul_sub, hs.1, sub_mul, one_mul, mul_assoc, hu,
      mul_zero, sub_zero]
  calc _ = w * (slashC (turn e z) * epC X.m 0 (turn b' x' + turn e z)) * V *
        (epC X.m 0 (turn b x + turn e z) * slashC (turn e z) * u) := by simp only [mul_assoc]
    _ = _ := by rw [h1, h2]

/-- **One other photon.** Between spinors on the shell, which the one-loop self-energy annihilates,
the vertex graphs with a longitudinal photon are `H` times the one-loop vertex with its counterterm,
for any momentum transfer. -/
theorem long_vertex_one (L : Longitudinal h e) (hb' : X.Offsets b' e) (hb : X.Offsets b e)
    (x' x : Pt) (V : Mat) {w u : Mat} (hw : w * inv X.m (turn b' x') = 0)
    (hw' : w * X.selfOne (turn b' x') = 0) (hu : inv X.m (turn b x) * u = 0)
    (hu' : X.selfOne (turn b x) * u = 0) :
    matInt volume (fun z =>
        h z • (w * X.vertexGraphs (turn e z) V (turn b' x') (turn b x) * u)) =
      (∫ z, h z) • (w * X.vertexOne V (turn b' x') (turn b x) * u) := by
  have hL := L.linear fun μ => w * X.vertexZero (unit μ) V (turn b' x') (turn b x) * u
  have lin (z : Pt) : ∑ μ, turn e z μ • (w * X.vertexZero (unit μ) V (turn b' x') (turn b x) * u) =
      w * X.vertexZero (turn e z) V (turn b' x') (turn b x) * u := by
    rw [Loop₁.vertexZero_linear hb'.loop hb.loop x' x (turn e z)]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  simp only [lin] at hL
  have i1 := MatIntegrable.smul_const L.integrable
    (w * X.vertexOne V (turn b' x') (turn b x) * u)
  simp only [Loop₁.vertexGraphs_shell hb' hb x' x _ V hw hw' hu hu', smul_add]
  rw [matInt_add i1 hL.1, hL.2, matInt_smul_const, add_zero]

end Integrals

/-! ### The double zero at the shell -/

/-- **A function with a double zero has the value zero and the slope zero.** -/
theorem double_zero {f : ℝ → ℂ} {m K : ℝ} (h : ∀ᶠ E in 𝓝 m, ‖f E‖ ≤ K * |E - m| ^ 2) :
    f m = 0 ∧ HasDerivAt f 0 m := by
  have h0 : f m = 0 := by simpa using h.self_of_nhds
  refine ⟨h0, ?_⟩
  rw [hasDerivAt_iff_isLittleO]
  simp only [h0, smul_zero, sub_zero]
  have h1 : f =O[𝓝 m] fun E => (E - m) ^ 2 := Asymptotics.IsBigO.of_bound K (h.mono fun E hE => by
    simpa using hE)
  refine h1.trans_isLittleO ?_
  have h2 : Tendsto (fun E : ℝ => E - m) (𝓝 m) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto (x := m) (f := fun E => id E - m)
  simpa [pow_two] using ((Asymptotics.isLittleO_one_iff ℝ).mpr h2).mul_isBigO
    (Asymptotics.isBigO_refl (fun E : ℝ => E - m) (𝓝 m))

section Rest
variable {ι : Type*} [Fintype ι] {X : Loop₁ ι} {e : ℝ} {h : Pt → ℂ} {w u : Mat}

/-- The momentum at rest with the energy `E`. -/
noncomputable def rest₀ (E : ℝ) : Fin 4 → ℂ := turn E 0

theorem inv_rest (m E : ℝ) : inv m (rest₀ E) = (m : ℂ) • 1 - (E : ℂ) • Dirac.gamma 0 := by
  have h : slashC (rest₀ E) = -((E : ℂ) • Dirac.gamma 0) := by
    simp [slashC, rest₀, turn, Fin.sum_univ_succ, Minkowski.metric]
  rw [inv, h]; abel

theorem inv_rest_mul (m E : ℝ) (hu : Dirac.gamma 0 * u = u) :
    inv m (rest₀ E) * u = ((m - E : ℝ) : ℂ) • u := by
  rw [inv_rest, sub_mul, smul_mul_assoc, smul_mul_assoc, hu, one_mul, ← sub_smul, ofReal_sub]

theorem mul_inv_rest (m E : ℝ) (hw : w * Dirac.gamma 0 = w) :
    w * inv m (rest₀ E) = ((m - E : ℝ) : ℂ) • w := by
  rw [inv_rest, mul_sub, mul_smul_comm, mul_smul_comm, hw, mul_one, ← sub_smul, ofReal_sub]

/-- A bound for all entries of a matrix. -/
theorem entry_bound (A : Mat) : ∃ C, 0 ≤ C ∧ ∀ i j, ‖A i j‖ ≤ C :=
  ⟨∑ i, ∑ j, ‖A i j‖, by positivity, fun i j =>
    (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))⟩

/-- **The self-energy with no other photon has a double zero at the shell**, after the share. -/
theorem long_self_zero_small (L : Longitudinal h e) (hb : |X.m + e| < X.b₀)
    (hu : Dirac.gamma 0 * u = u) (hw : w * Dirac.gamma 0 = w) : ∃ K, ∀ᶠ E in 𝓝 X.m, ∀ i j,
      ‖(w * (matInt volume (fun z => h z •
          (slashC (turn e z) * epC X.m 0 (rest₀ E + turn e z) * slashC (turn e z))) +
        (∫ z, h z) • inv X.m (rest₀ E)) * u) i j‖ ≤ K * |E - X.m| ^ 2 := by
  obtain ⟨C, hC, h1, -⟩ := line_bounds X
  obtain ⟨W, hW, hw'⟩ := entry_bound w
  obtain ⟨U, hU, hu'⟩ := entry_bound u
  have hc : ∀ᶠ E in 𝓝 X.m, |E + e| < X.b₀ :=
    ((continuous_id.add continuous_const).abs.tendsto X.m).eventually_lt_const hb
  refine ⟨4 * (4 * (W * ((∫ z, ‖h z‖) * C)) * U), hc.mono fun E hE i j => ?_⟩
  have key := long_self_zero L hE.le 0
  change matInt volume (fun z => h z • (slashC (turn e z) * epC X.m 0 (rest₀ E + turn e z) *
    slashC (turn e z))) = _ at key
  have e1 : w * (matInt volume (fun z => h z •
      (slashC (turn e z) * epC X.m 0 (rest₀ E + turn e z) * slashC (turn e z))) +
        (∫ z, h z) • inv X.m (rest₀ E)) * u =
      (((X.m - E : ℝ) : ℂ) * ((X.m - E : ℝ) : ℂ)) • (w * lineInt X h e (rest₀ E) * u) := by
    rw [key]
    change w * (inv X.m (rest₀ E) * lineInt X h e (rest₀ E) * inv X.m (rest₀ E) -
      (∫ z, h z) • inv X.m (rest₀ E) + (∫ z, h z) • inv X.m (rest₀ E)) * u = _
    rw [sub_add_cancel]
    calc _ = (w * inv X.m (rest₀ E)) * lineInt X h e (rest₀ E) * (inv X.m (rest₀ E) * u) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [inv_rest_mul _ _ hu, mul_inv_rest _ _ hw]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 (i j : Fin 4) : ‖lineInt X h e (rest₀ E) i j‖ ≤ (∫ z, ‖h z‖) * C :=
    L.matInt_bound (fun z i j => by rw [rest₀, turn_add]; exact h1 _ hE.le _ i j) i j
  rw [e1, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
    abs_sub_comm, ← pow_two, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_mul_le_four (norm_mul_le_four hw' h2) hu' i j) (by positivity)

/-- **The self-energy with one other photon has a double zero at the shell**, after the shares, if
the one-loop self-energy with its counterterm has a zero there. -/
theorem long_self_one_small (L : Longitudinal h e) (hb : |X.m + e| < X.b₀)
    (hd : |X.m + X.d| < X.b₀) (hed : |X.m + e + X.d| < X.b₀) (hu : Dirac.gamma 0 * u = u)
    (hw : w * Dirac.gamma 0 = w) {S : ℝ} (hS : ∀ᶠ E in 𝓝 X.m, ∀ i j,
      ‖(X.selfOne (rest₀ E) * u) i j‖ ≤ S * |E - X.m| ∧
        ‖(w * X.selfOne (rest₀ E)) i j‖ ≤ S * |E - X.m|) : ∃ K, ∀ᶠ E in 𝓝 X.m, ∀ i j,
      ‖(w * (matInt volume (fun z => h z • X.selfGraphs (turn e z) (rest₀ E)) -
        (∫ z, h z) • X.selfOne (rest₀ E)) * u) i j‖ ≤ K * |E - X.m| ^ 2 := by
  obtain ⟨C, hC, h1, h2⟩ := line_bounds X
  obtain ⟨W, hW, hw'⟩ := entry_bound w
  obtain ⟨U, hU, hu'⟩ := entry_bound u
  have hc : ∀ᶠ E in 𝓝 X.m, |E + e| < X.b₀ :=
    ((continuous_id.add continuous_const).abs.tendsto X.m).eventually_lt_const hb
  have hc' : ∀ᶠ E in 𝓝 X.m, |E + X.d| < X.b₀ :=
    ((continuous_id.add continuous_const).abs.tendsto X.m).eventually_lt_const hd
  have hc'' : ∀ᶠ E in 𝓝 X.m, |E + e + X.d| < X.b₀ :=
    (((continuous_id.add continuous_const).add continuous_const).abs.tendsto
      X.m).eventually_lt_const hed
  set H := (∫ z, ‖h z‖) * C
  refine ⟨4 * (4 * (W * H) * U) + 4 * (4 * (W * H) * S) + 4 * (4 * (S * H) * U), ?_⟩
  filter_upwards [hc, hc', hc'', hS] with E g1 g2 g3 g4 i j
  have o : X.Offsets E e := ⟨g1.le, g2.le, g3.le⟩
  have key := long_self_one L o 0
  change matInt volume (fun z => h z • X.selfGraphs (turn e z) (rest₀ E)) =
    (∫ z, h z) • X.selfOne (rest₀ E) + (inv X.m (rest₀ E) * chainInt X h e (rest₀ E) *
      inv X.m (rest₀ E) - inv X.m (rest₀ E) * lineInt X h e (rest₀ E) * X.selfOne (rest₀ E) -
        X.selfOne (rest₀ E) * lineInt X h e (rest₀ E) * inv X.m (rest₀ E)) at key
  have b1 (i j : Fin 4) : ‖lineInt X h e (rest₀ E) i j‖ ≤ H :=
    L.matInt_bound (fun z i j => by rw [rest₀, turn_add]; exact h1 _ g1.le _ i j) i j
  have b2 (i j : Fin 4) : ‖chainInt X h e (rest₀ E) i j‖ ≤ H :=
    L.matInt_bound (fun z i j => by rw [rest₀, turn_add]; exact h2 _ g1.le g3.le _ i j) i j
  set a := inv X.m (rest₀ E) with ha
  set σ := X.selfOne (rest₀ E)
  set Y := lineInt X h e (rest₀ E)
  set Z := chainInt X h e (rest₀ E)
  have hau : a * u = ((X.m - E : ℝ) : ℂ) • u := inv_rest_mul _ _ hu
  have hwa : w * a = ((X.m - E : ℝ) : ℂ) • w := mul_inv_rest _ _ hw
  set r := |E - X.m|
  have hr : ‖((X.m - E : ℝ) : ℂ)‖ = r := by rw [norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hr0 : 0 ≤ r := abs_nonneg _
  have e1 : w * (matInt volume (fun z => h z • X.selfGraphs (turn e z) (rest₀ E)) -
      (∫ z, h z) • σ) * u =
      ((X.m - E : ℝ) : ℂ) • (((X.m - E : ℝ) : ℂ) • (w * Z * u)) -
        ((X.m - E : ℝ) : ℂ) • (w * Y * (σ * u)) - ((X.m - E : ℝ) : ℂ) • (w * σ * Y * u) := by
    rw [key, add_sub_cancel_left]
    calc _ = (w * a) * Z * (a * u) - (w * a) * Y * (σ * u) - w * σ * Y * (a * u) := by
          simp only [mul_sub, sub_mul, mul_assoc]
      _ = _ := by rw [hau, hwa]; simp only [smul_mul_assoc, mul_smul_comm]
  have t1 := norm_mul_le_four (norm_mul_le_four hw' b2) hu' i j
  have t2 := norm_mul_le_four (norm_mul_le_four hw' b1) (fun i j => (g4 i j).1) i j
  have t3 := norm_mul_le_four (norm_mul_le_four (fun i j => (g4 i j).2) b1) hu' i j
  rw [e1, Matrix.sub_apply, Matrix.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, hr]
  calc _ ≤ r * (r * (4 * (4 * (W * H) * U))) + r * (4 * (4 * (W * H) * (S * r))) +
        r * (4 * (4 * (S * r * H) * U)) := by gcongr
    _ = _ := by ring

end Rest

end QED.FourLoop.SetThree.Ward
end
