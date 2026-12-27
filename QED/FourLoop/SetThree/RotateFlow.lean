/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateLine
public import QED.FourLoop.SetFour.LinkSum

/-!
# The full rotation with a derivative in the external momenta

The external momenta `y 0`, `y 1` run through a closed ball around a point `y₀`, and the
prescription through `[0, 1]` (`Near`). The loop energies are shifted by constants (`nearRoute`).

`Flow c y₀ ρ a e G`: the family `G ε y w` is in the class `Tilt` with the exponents `e`, and on the
rotated path at the prescription zero it has partial derivatives in the components of the external
momenta which are again in the class `Tilt` with the exponents `e`. The class is closed under sums
and products. If the majorant is integrable, the energy-first integral converges for `ε → 0` to the
rotated integral, at every `y` near `y₀` (`Flow.tendsto`); the rotated integral is differentiable
at `y₀`, and its derivative is the integral of the derivative (`Flow.hasFDerivAt`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.FourLoop.Link

namespace QED.FourLoop.SetThree

/-- Two external momenta. -/
abbrev Ext := Fin 2 → Fin 4 → ℝ

/-- Prescriptions between zero and one, and external momenta in a closed ball. -/
abbrev Near (y₀ : Ext) (ρ : ℝ) := {x : ℝ × Ext // x ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y₀ ρ}

/-- The path of the rotation with the constant shifts `c` of the loop energies. -/
def nearRoute (c : Fin 3 → ℝ) (y₀ : Ext) (ρ : ℝ) : Route (Near y₀ ρ) where
  ε := fun ω => ω.1.1
  c := fun _ => c
  β := fun _ => 0
  ε_nonneg := fun ω => ω.2.1.1
  ε_le := fun ω => ω.2.1.2
  ε_cont := continuous_fst.comp continuous_subtype_val
  c_cont := continuous_const
  β_cont := continuous_const

/-- A point of the rotated path. -/
def turnPt (c : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : CLoops :=
  tl c 0 I (fun s => ℓ s 0) fun s => Fin.tail (ℓ s)

theorem turnPt_eq (c : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    turnPt c ℓ = QED.ChainProof.SetECtProj.shiftPt I c ℓ := by
  funext s
  simp [turnPt, tl, Link.lift, QED.ChainProof.SetECtProj.shiftPt, QED.ChainProof.RepsIntBB.mk,
    Fin.tail]

/-- The component `ν` of the external momentum `s`. -/
noncomputable def part (s : Fin 2) (ν : Fin 4) : Ext →L[ℝ] ℂ :=
  ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 4 → ℝ) s))

@[simp] theorem part_apply (s : Fin 2) (ν : Fin 4) (y : Ext) : part s ν y = (y s ν : ℂ) := rfl

variable {c : Fin 3 → ℝ} {y₀ : Ext} {ρ : ℝ} {n : ℕ} {a : Fin n → Fin 3 → ℤ} {e e' : Fin n → ℕ}
  {G G' : ℝ → Ext → CLoops → ℂ}

/-- The family over `Near`. -/
abbrev onNear (y₀ : Ext) (ρ : ℝ) (G : ℝ → Ext → CLoops → ℂ) : Near y₀ ρ → CLoops → ℂ :=
  fun ω w => G ω.1.1 ω.1.2 w

/-- A family in the class `Tilt` with partial derivatives `g` in the same class, along the external
momenta and at the prescription zero. -/
def FlowWith (c : Fin 3 → ℝ) (y₀ : Ext) (ρ : ℝ) (a : Fin n → Fin 3 → ℤ) (e : Fin n → ℕ)
    (G : ℝ → Ext → CLoops → ℂ) (g : Fin 2 → Fin 4 → ℝ → Ext → CLoops → ℂ) : Prop :=
  Tilt (nearRoute c y₀ ρ) a e (onNear y₀ ρ G) ∧
    (∀ s ν, Tilt (nearRoute c y₀ ρ) a e (onNear y₀ ρ (g s ν))) ∧
    ∀ y ∈ Metric.ball y₀ ρ, ∀ ℓ, HasFDerivAt (fun y => G 0 y (turnPt c ℓ))
      (∑ s, ∑ ν, g s ν 0 y (turnPt c ℓ) • part s ν) y

/-- A family in the class `Tilt` whose partial derivatives are in the same class. -/
def Flow (c : Fin 3 → ℝ) (y₀ : Ext) (ρ : ℝ) (a : Fin n → Fin 3 → ℤ) (e : Fin n → ℕ)
    (G : ℝ → Ext → CLoops → ℂ) : Prop := ∃ g, FlowWith c y₀ ρ a e G g

namespace Flow

theorem mono (h : Flow c y₀ ρ a e' G) (he : e ≤ e') : Flow c y₀ ρ a e G := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1.mono he, fun s ν => (h2 s ν).mono he, h3⟩

/-- A family that does not depend on the external momenta. -/
theorem of_tilt {G : ℝ → CLoops → ℂ}
    (h : Tilt (nearRoute c y₀ ρ) a e (onNear y₀ ρ fun ε _ w => G ε w)) :
    Flow c y₀ ρ a e fun ε _ w => G ε w := by
  refine ⟨fun _ _ _ _ _ => 0, h, fun _ _ => Tilt.zero, fun y _ ℓ => ?_⟩
  refine (hasFDerivAt_const (𝕜 := ℝ) (G 0 (turnPt c ℓ)) y).congr_fderiv ?_
  ext v
  simp only [_root_.zero_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, zero_mul,
    Finset.sum_const_zero]

theorem const (z : ℂ) : Flow c y₀ ρ a 0 fun _ _ _ => z := of_tilt (G := fun _ _ => z) (Tilt.const z)

theorem mul (h : Flow c y₀ ρ a e G) (h' : Flow c y₀ ρ a e' G') :
    Flow c y₀ ρ a (e + e') fun ε y w => G ε y w * G' ε y w := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  refine ⟨fun s ν ε y w => G ε y w * g' s ν ε y w + g s ν ε y w * G' ε y w, h1.mul h1',
    fun s ν => (h1.mul (h2' s ν)).add ((h2 s ν).mul h1'), fun y hy ℓ => ?_⟩
  refine ((h3 y hy ℓ).mul (h3' y hy ℓ)).congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.smul_apply,
    _root_.sum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ν _ => by ring

theorem add (h : Flow c y₀ ρ a e G) (h' : Flow c y₀ ρ a e G') :
    Flow c y₀ ρ a e fun ε y w => G ε y w + G' ε y w := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  refine ⟨fun s ν ε y w => g s ν ε y w + g' s ν ε y w, h1.add h1',
    fun s ν => (h2 s ν).add (h2' s ν), fun y hy ℓ => ?_⟩
  refine ((h3 y hy ℓ).add (h3' y hy ℓ)).congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]

theorem zero : Flow c y₀ ρ a e fun _ _ _ => 0 := of_tilt (G := fun _ _ => 0) Tilt.zero

theorem sum {ι : Type*} (S : Finset ι) {G : ι → ℝ → Ext → CLoops → ℂ}
    (h : ∀ i ∈ S, Flow c y₀ ρ a e (G i)) : Flow c y₀ ρ a e fun ε y w => ∑ i ∈ S, G i ε y w := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (S : Finset ι) {G : ι → ℝ → Ext → CLoops → ℂ} {e : ι → Fin n → ℕ}
    (h : ∀ i ∈ S, Flow c y₀ ρ a (e i) (G i)) :
    Flow c y₀ ρ a (∑ i ∈ S, e i) fun ε y w => ∏ i ∈ S, G i ε y w := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 1
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Flow

/-! ### The electron propagator -/

theorem lc_ext (r : Fin 3 → ℤ) (q : Fin 4 → ℝ) (w : CLoops) (ν : Fin 4) :
    lc r q w ν = lc r 0 w ν + (q ν : ℂ) := by
  simp [lc, cv]

/-- The derivative of a denominator in the external momentum of its line. -/
theorem hasFDerivAt_denC (M : ℝ) (r : Fin 3 → ℤ) (s : Fin 2) (w : CLoops) (y : Ext) :
    HasFDerivAt (fun y : Ext => denC M 0 (lc r (y s) w))
      (∑ ν, (2 * lowerC (lc r (y s) w) ν) • part s ν) y := by
  have h1 (ν : Fin 4) : HasFDerivAt (fun y : Ext => lc r (y s) w ν) (part s ν) y := by
    have h := (part s ν).hasFDerivAt (x := y) |>.const_add (lc r 0 w ν)
    exact h.congr_of_eventuallyEq (.of_forall fun y => lc_ext r (y s) w ν)
  have h2 : HasFDerivAt (fun y : Ext => dotC (lc r (y s) w) (lc r (y s) w)) _ y :=
    HasFDerivAt.fun_sum fun μ _ => HasFDerivAt.fun_sum fun ν _ =>
      ((h1 μ).const_mul (Minkowski.metric μ ν : ℂ)).mul (h1 ν)
  refine ((h2.add_const ((M : ℂ) ^ 2)).sub_const (((0 : ℝ) : ℂ) * I)).congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.smul_apply,
    smul_eq_mul, part_apply, lowerC, Fin.sum_univ_four,
    Minkowski.metric]
  simp
  ring

section Line

variable {j : Fin n} {r : Fin 3 → ℤ} {s : Fin 2} {M : ℝ}

theorem tilt_mono_two {G : Near y₀ ρ → CLoops → ℂ}
    (h : Tilt (nearRoute c y₀ ρ) a (Pi.single j 1 + Pi.single j 1) G) :
    Tilt (nearRoute c y₀ ρ) a (Pi.single j 1) G :=
  h.mono (le_add_of_nonneg_right zero_le)

/-- An affine function of the momentum of a line over its denominator, with the derivative in the
external momentum `y s` of the line. -/
theorem Flow.affine (hq : Ray (nearRoute c y₀ ρ) a j r fun ω => ω.1.2 s)
    (hs : Safe (nearRoute c y₀ ρ) r (fun ω => ω.1.2 s) M) (z : ℂ) (u : Fin 4 → ℂ) :
    Flow c y₀ ρ a (Pi.single j 1) fun ε y w =>
      (z + ∑ ν, u ν * lc r (y s) w ν) * (denC M ε (lc r (y s) w))⁻¹ := by
  classical
  set D : ℝ → Ext → CLoops → ℂ := fun ε y w => denC M ε (lc r (y s) w)
  set N : ℝ → Ext → CLoops → ℂ := fun _ y w => z + ∑ ν, u ν * lc r (y s) w ν
  have hinv : Tilt (nearRoute c y₀ ρ) a (Pi.single j 1) (onNear y₀ ρ fun ε y w => (D ε y w)⁻¹) :=
    (Tilt.inv hq hs).mono (Pi.single_le_single.2 (by norm_num))
  have hlow (ν : Fin 4) : Tilt (nearRoute c y₀ ρ) a (Pi.single j 1)
      (onNear y₀ ρ fun ε y w => (0 + ∑ κ, (Minkowski.metric ν κ : ℂ) * lc r (y s) w κ) *
        (D ε y w)⁻¹) := Tilt.affine hq hs _ _
  refine ⟨fun t ν ε y w => if t = s then u ν * (D ε y w)⁻¹ - 2 * ((N ε y w * (D ε y w)⁻¹) *
    ((0 + ∑ κ, (Minkowski.metric ν κ : ℂ) * lc r (y s) w κ) * (D ε y w)⁻¹)) else 0,
    Tilt.affine hq hs z u, fun t ν => ?_, fun y hy ℓ => ?_⟩
  · by_cases ht : t = s
    · simp only [ht, ite_true]
      exact (hinv.const_mul _).sub
        ((tilt_mono_two ((Tilt.affine hq hs z u).mul (hlow ν))).const_mul 2)
    · simp only [ht, ite_false]
      exact Tilt.zero
  · set w := turnPt c ℓ
    have hy' : y ∈ Metric.closedBall y₀ ρ := Metric.ball_subset_closedBall hy
    have hne : D 0 y w ≠ 0 :=
      hs.flat_ne (⟨(0, y), ⟨le_rfl, zero_le_one⟩, hy'⟩ : Near y₀ ρ) _ _
    have h1 (ν : Fin 4) : HasFDerivAt (fun y : Ext => lc r (y s) w ν) (part s ν) y := by
      have h := (part s ν).hasFDerivAt (x := y) |>.const_add (lc r 0 w ν)
      exact h.congr_of_eventuallyEq (.of_forall fun y => lc_ext r (y s) w ν)
    have h2 : HasFDerivAt (fun y => N 0 y w) (∑ ν, u ν • part s ν) y :=
      (HasFDerivAt.fun_sum fun ν _ => (h1 ν).const_mul (u ν)).const_add z
    have h3 : HasFDerivAt (fun y => (D 0 y w)⁻¹) _ y :=
      (hasFDerivAt_inv' (𝕜 := ℝ) hne).comp y (hasFDerivAt_denC M r s w y)
    refine (h2.mul h3).congr_fderiv ?_
    ext v
    simp only [_root_.add_apply, _root_.smul_apply,
      _root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul, part_apply, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [lowerC, zero_add, Fin.sum_univ_four]
    ring

end Line

/-! ### Integration -/

namespace FlowWith

variable {g : Fin 2 → Fin 4 → ℝ → Ext → CLoops → ℂ}

/-- The point `(ε, y)`. -/
abbrev _root_.QED.FourLoop.SetThree.near {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) {y : Ext}
    (hy : y ∈ Metric.closedBall y₀ ρ) : Near y₀ ρ := ⟨(ε, y), hε, hy⟩

theorem integrable (h : FlowWith c y₀ ρ a e G g) (hf : Fair a e) {y : Ext}
    (hy : y ∈ Metric.closedBall y₀ ρ) : Integrable fun ℓ => G 0 y (turnPt c ℓ) :=
  h.1.turned_integrable_of hf (near ⟨le_rfl, zero_le_one⟩ hy)

theorem integrable_part (h : FlowWith c y₀ ρ a e G g) (hf : Fair a e) {y : Ext}
    (hy : y ∈ Metric.closedBall y₀ ρ) (s : Fin 2) (ν : Fin 4) :
    Integrable fun ℓ => g s ν 0 y (turnPt c ℓ) :=
  (h.2.1 s ν).turned_integrable_of hf (near ⟨le_rfl, zero_le_one⟩ hy)

/-- **The limit** `ε → 0` of the energy-first integral. -/
theorem tendsto (h : FlowWith c y₀ ρ a e G g) (hf : Fair a e) {y : Ext}
    (hy : y ∈ Metric.closedBall y₀ ρ) :
    Tendsto (fun ε => jointEnergyFirstIntegral 3 fun ℓ => G ε y fun s => cv (ℓ s)) (𝓝[>] 0)
      (𝓝 (I ^ 3 * ∫ ℓ, G 0 y (turnPt c ℓ))) := by
  have hR := h.1.rotates hf
  set ω : ℝ → Near y₀ ρ := fun ε => near (projIcc 0 1 zero_le_one ε).2 hy with hω
  have hcω : Continuous ω := by unfold ω near; fun_prop
  have hc : Continuous fun ε : ℝ =>
      I ^ 3 * ∫ ℓ, turned (nearRoute c y₀ ρ) (onNear y₀ ρ G) (ω ε) ℓ :=
    continuous_const.mul (hR.cont.comp hcω)
  have h0 : ω 0 = near ⟨le_rfl, zero_le_one⟩ hy := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    simp [hω, near]
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0] at ht
  refine ht.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
  have e1 : (projIcc 0 1 zero_le_one ε : ℝ) = ε :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hε.1.le, hε.2⟩)
  have h2 := hR.eq (ω ε) (by change 0 < (projIcc 0 1 zero_le_one ε : ℝ); rw [e1]; exact hε.1)
  rw [← h2]
  simp only [onNear, hω, e1]

/-- **The derivative of the rotated integral** is the integral of the derivative. -/
theorem hasFDerivAt (h : FlowWith c y₀ ρ a e G g) (hf : Fair a e) (hρ : 0 < ρ) :
    HasFDerivAt (fun y => ∫ ℓ, G 0 y (turnPt c ℓ))
      (∑ s, ∑ ν, (∫ ℓ, g s ν 0 y₀ (turnPt c ℓ)) • part s ν) y₀ := by
  have h0 : y₀ ∈ Metric.closedBall y₀ ρ := Metric.mem_closedBall_self hρ.le
  choose K hK hb using fun s ν => (h.2.1 s ν).turned_le
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun y ℓ => G 0 y (turnPt c ℓ))
    (F' := fun y ℓ => ∑ s, ∑ ν, g s ν 0 y (turnPt c ℓ) • part s ν)
    (bound := fun ℓ => ∑ s, ∑ ν, K s ν * majF a e ℓ * ‖part s ν‖)
    (Metric.ball_mem_nhds y₀ hρ) ?_ (h.integrable hf h0) ?_ ?_ ?_
    (.of_forall fun ℓ y hy => h.2.2 y hy ℓ)
  · refine key.congr_fderiv ?_
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun ν _ =>
      (h.integrable_part hf h0 s ν).smul_const _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun ν _ => (h.integrable_part hf h0 s ν).smul_const _]
    exact Finset.sum_congr rfl fun ν _ => integral_smul_const _ _
  · filter_upwards [Metric.ball_mem_nhds y₀ hρ] with y hy
    exact (h.integrable hf (Metric.ball_subset_closedBall hy)).aestronglyMeasurable
  · exact (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun ν _ =>
      (h.integrable_part hf h0 s ν).smul_const (part s ν)).aestronglyMeasurable
  · refine .of_forall fun ℓ y hy => ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun ν _ => ?_))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb s ν (near ⟨le_rfl, zero_le_one⟩
      (Metric.ball_subset_closedBall hy)) ℓ) (norm_nonneg _)
  · exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun ν _ =>
      ((hf.four.const_mul _).mul_const _)

end FlowWith

/-- The energy-first integral exists at every positive prescription. -/
theorem Flow.integrable (h : Flow c y₀ ρ a e G) (hf : Fair a e) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {y : Ext} (hy : y ∈ Metric.closedBall y₀ ρ) :
    jointEnergyFirstIntegrable 3 fun ℓ => G ε y fun s => cv (ℓ s) := by
  obtain ⟨g, h⟩ := h
  exact h.1.integrable_of hf (ω := near ⟨hε.1.le, hε.2⟩ hy) hε.1

/-- **The derivative along a curve** through the center of the ball: the derivative goes under the
rotated integral. -/
theorem Flow.hasDerivAt (h : Flow c y₀ ρ a e G) (hf : Fair a e) (hρ : 0 < ρ) {γ : ℝ → Ext}
    {v : Ext} (hγ : HasDerivAt γ v 0) (h0 : γ 0 = y₀) :
    (Integrable fun ℓ => deriv (fun t => G 0 (γ t) (turnPt c ℓ)) 0) ∧
      HasDerivAt (fun t => ∫ ℓ, G 0 (γ t) (turnPt c ℓ))
        (∫ ℓ, deriv (fun t => G 0 (γ t) (turnPt c ℓ)) 0) 0 := by
  obtain ⟨g, h⟩ := h
  have hb : y₀ ∈ Metric.closedBall y₀ ρ := Metric.mem_closedBall_self hρ.le
  have e1 (ℓ : Fin 3 → Fin 4 → ℝ) : deriv (fun t => G 0 (γ t) (turnPt c ℓ)) 0 =
      ∑ s, ∑ ν, g s ν 0 y₀ (turnPt c ℓ) * (v s ν : ℂ) := by
    have h1 := (h.2.2 y₀ (Metric.mem_ball_self hρ) ℓ).comp_hasDerivAt_of_eq (0 : ℝ) hγ h0.symm
    refine h1.deriv.trans ?_
    simp [_root_.sum_apply]
  have hi (s : Fin 2) (ν : Fin 4) :
      Integrable fun ℓ => g s ν 0 y₀ (turnPt c ℓ) * (v s ν : ℂ) :=
    (h.integrable_part hf hb s ν).mul_const _
  simp only [e1]
  refine ⟨integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun ν _ => hi s ν, ?_⟩
  refine ((h.hasFDerivAt hf hρ).comp_hasDerivAt_of_eq (0 : ℝ) hγ h0.symm).congr_deriv ?_
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun ν _ => hi s ν]
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun ν _ => hi s ν]
  exact Finset.sum_congr rfl fun ν _ => by
    simp [integral_mul_const]

end QED.FourLoop.SetThree

end
