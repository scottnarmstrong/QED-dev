/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateLowRead
public import QED.FourLoop.SetThree.AssemblyGraph

/-!
# Limits of finite sums of open-line graphs as rotated integrals

`RestLimit m S z K Y` contains all that is used about the limit `ε → 0⁺` of a vertex function `Y`
near the pair of external momenta at rest, if the limit is a finite sum of integrals `∫ K i` over
shifted contours, with coefficients `z i`: absolute convergence, the limit itself, its first
derivative along every curve, its Pauli projection, and value and first derivative at the mass shell
for equal external momenta.

* `RestLimit.of_vturns`: a finite sum of integrals that can be rotated has this property;
* `RestLimit.linkProj_eq`, `RestLimit.hasRestValue`: the Pauli projection of the limit.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.ChainProof.SetEFixed
open QED.ChainProof.SetECtProj QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtSmooth
open QED.ChainProof.SetECtLine (lineProd)
open QED.ThreeLoopE.SetETrace
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.GradedProof.X1D (pairY)

namespace QED.FourLoop.SetThree

/-! ### Sums and reflections of integrands that can be rotated -/

section Turns

variable {L : ℕ} {c : Fin L → ℝ} {y₀ : Ext} {ρ : ℝ} {F : ℝ → Ext → (Fin L → Fin 4 → ℂ) → ℂ}

theorem Turns.mono (h : Turns c y₀ ρ F) {r : ℝ} (hr : r ≤ ρ) : Turns c y₀ r F := by
  have hs := Metric.closedBall_subset_closedBall (x := y₀) hr
  exact ⟨fun ε hε y hy => h.exist ε hε y (hs hy), fun ε hε y hy => h.value ε hε y (hs hy),
    fun ε hε y hy => h.flat ε hε y (hs hy), fun y hy => h.limit y (hs hy), h.diff, h.point, h.curve⟩

/-- A finite linear combination. -/
theorem Turns.sum {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    {F : ι → ℝ → Ext → (Fin L → Fin 4 → ℂ) → ℂ} (hρ : 0 < ρ) (h : ∀ i ∈ s, Turns c y₀ ρ (F i)) :
    Turns c y₀ ρ fun ε y k => ∑ i ∈ s, w i * F i ε y k := by
  have hb : y₀ ∈ Metric.closedBall y₀ ρ := Metric.mem_closedBall_self hρ.le
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hi {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) {y : Ext} (hy : y ∈ Metric.closedBall y₀ ρ) :
      ∫ ℓ, ∑ i ∈ s, w i * F i ε y (shiftPt I c ℓ) =
        ∑ i ∈ s, w i * ∫ ℓ, F i ε y (shiftPt I c ℓ) := by
    rw [integral_finsetSum _ fun i hi => ((h i hi).flat ε hε y hy).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hp (i) (hi : i ∈ s) (ℓ : Fin L → Fin 4 → ℝ) {γ : ℝ → Ext} {v : Ext}
      (hγ : HasDerivAt γ v 0) (h1 : γ 0 = y₀) :
      DifferentiableAt ℝ (fun t => F i 0 (γ t) (shiftPt I c ℓ)) 0 :=
    DifferentiableAt.comp (g := fun y => F i 0 y (shiftPt I c ℓ)) (0 : ℝ)
      (by rw [h1]; exact (h i hi).point ℓ) hγ.differentiableAt
  refine ⟨fun ε hε y hy => ?_, fun ε hε y hy => ?_, fun ε hε y hy => ?_, fun y hy => ?_, ?_,
    fun ℓ => ?_, fun {γ v} hγ h1 => ?_⟩
  · exact QED.GradedProof.SE2.jointEnergyFirstIntegrable_sum s w _
      fun i hi => (h i hi).exist ε hε y hy
  · rw [QED.GradedProof.SE2.jointEnergyFirstIntegral_sum s w _ fun i hi => (h i hi).exist ε hε y hy,
      hi ⟨hε.1.le, hε.2⟩ hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(h i hi).value ε hε y hy]
    ring
  · exact integrable_finsetSum _ fun i hi => ((h i hi).flat ε hε y hy).const_mul _
  · rw [hi h0 hy]
    refine (tendsto_finsetSum s fun i hi => ((h i hi).limit y hy).const_mul (w i)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    exact (hi ⟨hε.1.le, hε.2⟩ hy).symm
  · refine (DifferentiableAt.fun_sum fun i hi =>
      (h i hi).diff.const_mul (w i)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds y₀ hρ] with y hy using hi h0 hy
  · exact DifferentiableAt.fun_sum fun i hi => ((h i hi).point ℓ).const_mul _
  · have hd (ℓ : Fin L → Fin 4 → ℝ) :
        deriv (fun t => ∑ i ∈ s, w i * F i 0 (γ t) (shiftPt I c ℓ)) 0 =
          ∑ i ∈ s, w i * deriv (fun t => F i 0 (γ t) (shiftPt I c ℓ)) 0 := by
      rw [deriv_fun_sum fun i hi => (hp i hi ℓ hγ h1).const_mul _]
      exact Finset.sum_congr rfl fun i _ => deriv_const_mul_field _
    simp only [hd]
    refine ⟨integrable_finsetSum _ fun i hi => ((h i hi).curve hγ h1).1.const_mul _, ?_⟩
    rw [integral_finsetSum _ fun i hi => ((h i hi).curve hγ h1).1.const_mul _]
    simp only [integral_const_mul]
    refine (HasDerivAt.fun_sum fun i hi =>
      ((h i hi).curve hγ h1).2.const_mul (w i)).congr_of_eventuallyEq ?_
    have hγ' : Tendsto γ (𝓝 0) (𝓝 y₀) := h1 ▸ hγ.continuousAt.tendsto
    filter_upwards [hγ'.eventually (Metric.closedBall_mem_nhds y₀ hρ)] with t ht using hi h0 ht

theorem shiftPt_neg (c : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    -shiftPt I (-c) ℓ = shiftPt I c (-ℓ) := by
  funext s μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [shiftPt]
    ring
  · simp [shiftPt]

theorem jointEnergyFirstIntegrable_reflect {G : (Fin L → Fin 4 → ℝ) → ℂ}
    (h : jointEnergyFirstIntegrable L G) : jointEnergyFirstIntegrable L fun ℓ => G (-ℓ) := by
  have e (v : Fin L → Fin 3 → ℝ) (t : Fin L → ℝ) :
      (-(fun s => (Fin.cons (t s) (v s) : Fin 4 → ℝ))) =
        fun s => (Fin.cons ((-t) s) ((-v) s) : Fin 4 → ℝ) := by
    funext s μ
    refine Fin.cases ?_ (fun i => ?_) μ <;> simp
  refine ⟨fun v => ?_, ?_⟩
  · simp only [e]
    exact (h.1 (-v)).comp_neg
  · simp only [e]
    refine h.2.comp_neg.congr (.of_forall fun v => ?_)
    exact (integral_neg_eq_self (fun t : Fin L → ℝ =>
      G fun s => (Fin.cons (t s) ((-v) s) : Fin 4 → ℝ)) _).symm

/-- The opposite sign of all loop momenta, on the contour with the opposite shifts. -/
theorem Turns.neg (h : Turns c y₀ ρ F) : Turns (-c) y₀ ρ fun ε y w => F ε y (-w) := by
  have hi (f : (Fin L → Fin 4 → ℂ) → ℂ) :
      ∫ ℓ, f (-shiftPt I (-c) ℓ) = ∫ ℓ, f (shiftPt I c ℓ) := by
    simp only [shiftPt_neg]
    exact integral_neg_eq_self (fun ℓ => f (shiftPt I c ℓ)) _
  have hg (f : (Fin L → Fin 4 → ℂ) → ℂ) (hf : Integrable fun ℓ => f (shiftPt I c ℓ)) :
      Integrable fun ℓ => f (-shiftPt I (-c) ℓ) := by
    simp only [shiftPt_neg]
    exact hf.comp_neg
  have e (ℓ : Fin L → Fin 4 → ℝ) : (-fun s => cv (ℓ s)) = fun s => cv ((-ℓ) s) := by
    funext s μ
    simp [cv]
  refine ⟨fun ε hε y hy => ?_, fun ε hε y hy => ?_, fun ε hε y hy => hg _ (h.flat ε hε y hy),
    fun y hy => ?_, ?_, fun ℓ => ?_, fun {γ v} hγ h1 => ?_⟩
  · simp only [e]
    exact jointEnergyFirstIntegrable_reflect (h.exist ε hε y hy)
  · simp only [e]
    rw [jointEnergyFirstIntegral_neg L fun ℓ => F ε y fun s => cv (ℓ s), hi (F ε y),
      h.value ε hε y hy]
  · simp only [fun ε => hi (F ε y)]
    exact h.limit y hy
  · simp only [fun y => hi (F 0 y)]
    exact h.diff
  · simp only [shiftPt_neg]
    exact h.point _
  · simp only [fun t => hi (F 0 (γ t))]
    obtain ⟨h2, h3⟩ := h.curve hγ h1
    have h4 := hi fun w => deriv (fun t => F 0 (γ t) w) 0
    have h5 := hg (fun w => deriv (fun t => F 0 (γ t) w) 0) h2
    exact ⟨h5, h3.congr_deriv h4.symm⟩

end Turns

section Vertex

variable {L : ℕ} {c : Fin L → ℝ} {m ρ : ℝ}

theorem VTurns.mono {K : ℝ → (Fin L → Fin 4 → ℂ) → VertexFun} (h : VTurns m c ρ K) {r : ℝ}
    (hr : r ≤ ρ) : VTurns m c r K := fun μ s t => (h μ s t).mono hr

/-- A common radius for finitely many integrands. -/
theorem exists_common {ι : Type*} (S : Finset ι) {L : ι → ℕ} {c : ∀ i, Fin (L i) → ℝ}
    {K : ∀ i, ℝ → (Fin (L i) → Fin 4 → ℂ) → VertexFun}
    (h : ∀ i ∈ S, ∃ ρ > 0, VTurns m (c i) ρ (K i)) :
    ∃ ρ > 0, ∀ i ∈ S, VTurns m (c i) ρ (K i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i S hi ih =>
    obtain ⟨r, hr, h1⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨r', hr', h2⟩ := h i (Finset.mem_insert_self i S)
    refine ⟨min r r', lt_min hr hr', fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h2.mono (min_le_right _ _)
    · exact (h1 j hj).mono (min_le_left _ _)

/-- A finite linear combination of integrands with the same contour. -/
theorem VTurns.sum {ι : Type*} (S : Finset ι) (w : ι → ℂ)
    {K : ι → ℝ → (Fin L → Fin 4 → ℂ) → VertexFun} (hρ : 0 < ρ)
    (h : ∀ i ∈ S, VTurns m c ρ (K i)) :
    VTurns m c ρ (fun ε k p' p μ => ∑ i ∈ S, w i • K i ε k p' p μ) ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Metric.closedBall (rest m) ρ, ∀ μ s t,
        efi (fun ε k p' p μ => ∑ i ∈ S, w i • K i ε k p' p μ) ε (y 0) (y 1) μ s t =
          ∑ i ∈ S, w i * efi (K i) ε (y 0) (y 1) μ s t := by
  constructor
  · intro μ s t
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Turns.sum S w hρ fun i hi => h i hi μ s t
  · intro ε hε y hy μ s t
    simp only [efi, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact QED.GradedProof.SE2.jointEnergyFirstIntegral_sum S w _
      fun i hi => (h i hi μ s t).exist ε hε y hy

end Vertex

/-! ### The limit of a finite sum -/

section Limit

variable {ι : Type*} {L : ι → ℕ}

/-- The vertex function `∑ i ∈ S, z i * ∫ ℓ, K i ℓ`, entry by entry. -/
noncomputable def total (S : Finset ι) (z : ι → ℂ)
    (K : ∀ i, (Fin (L i) → Fin 4 → ℝ) → VertexFun) : VertexFun := fun p' p μ =>
  Matrix.of fun s t => ∑ i ∈ S, z i * ∫ ℓ, K i ℓ p' p μ s t

/-- **The limit `ε → 0⁺` of `Y` near rest is the sum of the integrals of `K i`** with the
coefficients `z i`. All integrals converge absolutely, also those of the first derivatives at rest.
-/
structure RestLimit (m : ℝ) (S : Finset ι) (z : ι → ℂ)
    (K : ∀ i, (Fin (L i) → Fin 4 → ℝ) → VertexFun) (Y : ℝ → VertexFun) : Prop where
  /-- Convergence and limit at every pair near rest, on or off the mass shell. -/
  near : ∀ᶠ y : Ext in 𝓝 (rest m), (∀ i ∈ S, ∀ μ s t, Integrable fun ℓ =>
      K i ℓ (y 0) (y 1) μ s t) ∧ EntryLim Y (y 0) (y 1) (total S z K (y 0) (y 1))
  /-- The limit is jointly differentiable at rest. -/
  smooth : SmoothVertex m Y
  /-- The first derivative at rest along every curve goes under the integrals. -/
  curve : ∀ {γ : ℝ → Ext} {v : Ext}, HasDerivAt γ v 0 → γ 0 = rest m → ∀ i ∈ S, ∀ μ s t,
    (Integrable fun ℓ => deriv (fun u => K i ℓ (γ u 0) (γ u 1) μ s t) 0) ∧
      HasDerivAt (fun u => ∫ ℓ, K i ℓ (γ u 0) (γ u 1) μ s t)
        (∫ ℓ, deriv (fun u => K i ℓ (γ u 0) (γ u 1) μ s t) 0) 0
  /-- The Pauli projection goes under the integrals. -/
  proj : (∀ i ∈ S, Integrable fun ℓ => linkProj m (K i ℓ)) ∧
    linkProj m (total S z K) = ∑ i ∈ S, z i * ∫ ℓ, linkProj m (K i ℓ)
  /-- Value and first derivative at the mass shell for equal external momenta. -/
  shell : ∀ μ, (∀ i ∈ S, Integrable (fun ℓ => shellPart (fun p => K i ℓ p p μ) (-m)) ∧
      Integrable fun ℓ => deriv (shellPart fun p => K i ℓ p p μ) (-m)) ∧
    shellPart (fun p => total S z K p p μ) (-m) =
      ∑ i ∈ S, z i * ∫ ℓ, shellPart (fun p => K i ℓ p p μ) (-m) ∧
    HasDerivAt (shellPart fun p => total S z K p p μ)
      (∑ i ∈ S, z i * ∫ ℓ, deriv (shellPart fun p => K i ℓ p p μ) (-m)) (-m)

theorem shellPart_total (S : Finset ι) (w : ι → ℂ)
    (T : ι → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) :
    shellPart (fun p => ∑ i ∈ S, w i • T i p) = fun z => ∑ i ∈ S, w i * shellPart (T i) z := by
  funext z
  simp only [shellPart, Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
    Finset.sum_div, mul_div_assoc]

/-- **A finite sum of integrals that can be rotated.** The contour of the term `i` is `c i`. -/
theorem RestLimit.of_vturns {m : ℝ} {S : Finset ι} {c : ∀ i, Fin (L i) → ℝ} (w : ι → ℂ)
    {K : ∀ i, ℝ → (Fin (L i) → Fin 4 → ℂ) → VertexFun}
    (h : ∀ i ∈ S, ∃ ρ > 0, VTurns m (c i) ρ (K i)) {Y : ℝ → VertexFun}
    (hY : ∀ᶠ y : Ext in 𝓝 (rest m), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ μ s t,
      Y ε (y 0) (y 1) μ s t = ∑ i ∈ S, w i * efi (K i) ε (y 0) (y 1) μ s t) :
    RestLimit m S (fun i => w i * I ^ L i) (fun i ℓ => K i 0 (shiftPt I (c i) ℓ)) Y := by
  obtain ⟨ρ, hρ, hK⟩ := exists_common S h
  have hb : rest m ∈ Metric.closedBall (rest m) ρ := Metric.mem_closedBall_self hρ.le
  set W := total S (fun i => w i * I ^ L i) fun i ℓ => K i 0 (shiftPt I (c i) ℓ) with hW
  have hT : W = fun p' p μ => ∑ i ∈ S, w i • rotated (c i) (K i) p' p μ := by
    funext p' p μ
    ext s t
    simp only [hW, total, rotated, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, mul_assoc]
  have hlim : ∀ᶠ y : Ext in 𝓝 (rest m), EntryLim Y (y 0) (y 1) (W (y 0) (y 1)) := by
    filter_upwards [hY, Metric.closedBall_mem_nhds (rest m) hρ] with y h1 h2 μ s t
    simp only [hT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (tendsto_finsetSum S fun i hi =>
      ((hK i hi).tendsto h2 μ s t).const_mul (w i)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε using (h1 ε hε μ s t).symm
  refine ⟨?_, ?_, fun hγ h0 i hi μ s t => (hK i hi μ s t).curve hγ h0,
    ⟨fun i hi => ((hK i hi).proj hρ).1, ?_⟩, fun μ => ?_⟩
  · filter_upwards [hlim, Metric.closedBall_mem_nhds (rest m) hρ] with y h1 h2
    exact ⟨fun i hi μ s t => (hK i hi μ s t).flat 0 ⟨le_rfl, zero_le_one⟩ y h2, h1⟩
  · intro μ s t
    refine ⟨fun y => W (y 0) (y 1) μ s t, hlim.mono fun y hy => hy μ s t, ?_⟩
    simp only [hT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact DifferentiableAt.fun_sum fun i hi => ((hK i hi μ s t).diff.const_mul _).const_mul _
  · rw [← hW, hT, linkProj_sum S w fun i hi a μ s t => (hK i hi).differentiable a μ s t]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [((hK i hi).proj hρ).2, mul_assoc]
  · have hs (i) (hi : i ∈ S) := (hK i hi).shell hρ μ
      (T := fun p => rotated (c i) (K i) p p μ) (by
        have hc : Continuous fun p : Fin 4 → ℝ => pairY p p := by
          refine continuous_pi fun s => ?_
          fin_cases s <;> exact continuous_id
        filter_upwards [hc.continuousAt.eventually
          (Metric.closedBall_mem_nhds (rest m) hρ)] with p hp s t
        exact (hK i hi).tendsto hp μ s t)
    refine ⟨fun i hi => ⟨(hs i hi).1, (hs i hi).2.2.1⟩, ?_, ?_⟩
    · rw [← hW, hT, shellPart_total S w fun i p => rotated (c i) (K i) p p μ]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(hs i hi).2.1, mul_assoc]
    · rw [← hW, hT, shellPart_total S w fun i p => rotated (c i) (K i) p p μ]
      refine (HasDerivAt.fun_sum fun i hi => (hs i hi).2.2.2.const_mul (w i)).congr_deriv ?_
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

namespace RestLimit

variable {m : ℝ} {S : Finset ι} {z : ι → ℂ} {K : ∀ i, (Fin (L i) → Fin 4 → ℝ) → VertexFun}
  {Y : ℝ → VertexFun}

/-- Every vertex function that is the limit near rest agrees there with the sum of integrals. -/
theorem eq_near (h : RestLimit m S z K Y) {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), EntryLim Y x.1 x.2 (V x.1 x.2)) :
    ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), V x.1 x.2 = total S z K x.1 x.2 := by
  have hc : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => pairY x.1 x.2 := by
    refine continuous_pi fun s => ?_
    fin_cases s
    · exact continuous_fst
    · exact continuous_snd
  filter_upwards [hV, hc.continuousAt.eventually h.near] with x h1 h2 using h1.unique h2.2

/-- **The Pauli projection of the limit.** -/
theorem linkProj_eq (h : RestLimit m S z K Y) {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), EntryLim Y x.1 x.2 (V x.1 x.2)) :
    linkProj m V = ∑ i ∈ S, z i * ∫ ℓ, linkProj m (K i ℓ) := by
  rw [linkProj_congr (h.eq_near hV), h.proj.2]

/-- The limit and its projection in the form of `HasRestValue`. -/
theorem hasRestValue {X : Params} (h : RestLimit X.m S z K Y) :
    HasRestValue X Y (I * (X.e : ℂ)⁻¹ * ∑ i ∈ S, z i * ∫ ℓ, linkProj X.m (K i ℓ)) := by
  obtain ⟨V, hV, hL⟩ := h.smooth.exists_linkDiff
  exact ⟨V, hV, hL, by rw [h.linkProj_eq hL]⟩

end RestLimit

end Limit

end QED.FourLoop.SetThree
end
