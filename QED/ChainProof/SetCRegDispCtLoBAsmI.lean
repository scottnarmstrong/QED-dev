/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispCtLoBAsm
public import QED.ChainProof.SetCRegDispCtLoBGen
public import QED.TwoLoop.VPHalfAtGenAssembly

/-!
# One inserted vacuum polarization on the undoubled and the doubled vertex

Helper level for the mass part `QED.ChainProof.SetCRegDisp.CBLoBEq` of set (c), layer 4. The
hypotheses of the abstract assembly `QED/ChainProof/SetCRegDispCtLoBAsm.lean` for the two vertex
families that occur in the classes `CB0`, `CB1`, for any numerator `N` admitted by the engines
(continuous, at most quadratic in the energy, `‖N ℓ‖ ≤ C (1 + ‖ℓ‖)²`) and at least four photon-type
denominators:

* `undV`: the vertex `N/(D(p'+k) D(p+k) ∏ D_{M_i}(k))` with all prescriptions `ε`
  (`QED.TwoLoop.VPHalfAtLimit.prodIntegrand`); `asmGood_undV`, `tendsto_undV_pow`,
  `tendsto_undV_spec`;
* `dblV`: the same with the electron denominator of the line `d` doubled
  (`QED.ChainProof.CtLoB.dblProdIntegrand`); `asmGood_dblV`, `tendsto_dblV_pow`,
  `tendsto_dblV_spec`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace QED.ChainProof.CtLoB

open QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen

variable {m M₀ : ℝ} {p' p : Fin 4 → ℝ} {N : (Fin 4 → ℝ) → ℂ} {α : ℂ} {CN : ℝ}

/-! ### The undoubled vertex -/

/-- The undoubled vertex with all prescriptions `ε`. -/
noncomputable def undV (N : (Fin 4 → ℝ) → ℂ) (m : ℝ) {k : ℕ} (Ms : Fin (k + 2) → ℝ)
    (p' p : Fin 4 → ℝ) (ε : ℝ) (ℓ : Fin 4 → ℝ) : ℂ :=
  prodIntegrand N m Ms (fun _ => ε) ε p' p ℓ

theorem asmPow_undV (N : (Fin 4 → ℝ) → ℂ) (m : ℝ) {k : ℕ} (Ms : Fin (k + 2) → ℝ)
    (p' p : Fin 4 → ℝ) (j : ℕ) (ε : ℝ) :
    asmPow (undV N m Ms p' p) j ε = powInt N m j Ms (fun _ => ε) ε p' p := rfl

theorem asmSpec_undV (N : (Fin 4 → ℝ) → ℂ) (m : ℝ) {k : ℕ} (Ms : Fin (k + 2) → ℝ)
    (p' p : Fin 4 → ℝ) (j : ℕ) (M x ε : ℝ) :
    asmSpec (undV N m Ms p' p) j M x ε = specInt N m j Ms (fun _ => ε) ![M] ![x] ε p' p := by
  funext ℓ
  simp only [asmSpec, specInt, Fin.prod_univ_one, Matrix.cons_val_zero]
  rfl

theorem measurable_undV (hNc : Continuous N) (m : ℝ) {k : ℕ} (Ms : Fin (k + 2) → ℝ)
    (p' p : Fin 4 → ℝ) (ε : ℝ) : Measurable (undV N m Ms p' p ε) := by
  have hD : ∀ (M e : ℝ) (c : Fin 4 → ℝ), Measurable fun ℓ : Fin 4 → ℝ => denom M e (c + ℓ) :=
    fun M e c => (continuous_denom_joint continuous_const continuous_const
      (continuous_const.add continuous_id)).measurable
  have hD0 : ∀ (M e : ℝ), Measurable fun ℓ : Fin 4 → ℝ => denom M e ℓ := fun M e =>
    (continuous_denom_joint continuous_const continuous_const continuous_id).measurable
  unfold undV prodIntegrand
  exact hNc.measurable.mul (((hD m ε p').mul (hD m ε p)).inv.mul
    (Finset.measurable_prod _ fun j _ => (hD0 _ _).inv))

/-- Lifting the bound of one piece to the common bound. -/
theorem good_up {T K0 K1 K2 K3 : ℝ} (hT : 0 ≤ T) {G0 G1 G2 G3 : (Fin 3 → ℝ) → ℝ}
    {F : (Fin 4 → ℝ) → ℂ} {n : ℕ} {Kx : ℝ} {Gx : (Fin 3 → ℝ) → ℝ} (hn : n ≤ 3) (hKx : 0 ≤ Kx)
    (hGx : ∀ v, 0 ≤ Gx v) (hK : Kx ≤ K0 + K1 + K2 + K3)
    (hG : ∀ v, Gx v ≤ G0 v + G1 v + G2 v + G3 v)
    (hF : Good F ((1 + T) ^ n * Kx) (fun v => (1 + T) ^ n * Gx v)) :
    Good F ((1 + T) ^ 3 * (K0 + K1 + K2 + K3))
      (fun v => (1 + T) ^ 3 * (G0 v + G1 v + G2 v + G3 v)) := by
  have hT1 : 1 ≤ 1 + T := by linarith
  have pw : (1 + T) ^ n ≤ (1 + T) ^ 3 := pow_le_pow_right₀ hT1 hn
  refine hF.mono ?_ fun v => ?_
  · exact mul_le_mul pw hK hKx (by positivity)
  · exact mul_le_mul pw (hG v) (hGx v) (by positivity)

section Bounds

variable (hm : 0 < m) (hM₀ : 0 < M₀) (hp' : Minkowski.dot p' p' = -m ^ 2)
  (hp : Minkowski.dot p p = -m ^ 2) (hp0' : 0 < p' 0) (hp0 : 0 < p 0) (hNc : Continuous N)
  (hNq : ∀ v : Fin 3 → ℝ, ∃ β γ : ℂ, ∀ t : ℝ,
    N (Fin.cons t v : Fin 4 → ℝ) = α * (t : ℂ) ^ 2 + β * t + γ)
  (hNb : ∀ ℓ, ‖N ℓ‖ ≤ CN * (1 + ‖ℓ‖) ^ 2)
include hm hM₀ hp' hp hp0' hp0 hNc hNq hNb

/-- **The undoubled vertex satisfies the hypothesis of the assembly**, for at least four
photon-type denominators of masses `≥ M₀` and flavour masses `≥ M_lo ≥ M₀`. -/
theorem asmGood_undV {k : ℕ} (hk : 2 ≤ k) (Ms : Fin (k + 2) → ℝ) (hMs : ∀ i, M₀ ≤ Ms i)
    (P : Params) {Mlo : ℝ} (hMlo : M₀ ≤ Mlo) (hf : ∀ f, Mlo ≤ P.mass f) :
    ∃ C : ℝ, 0 ≤ C ∧ AsmGood P (undV N m Ms p' p) C := by
  obtain ⟨K0, hK0, g0⟩ := exists_good_powInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb 0 k (by omega)
  obtain ⟨K1, hK1, g1⟩ := exists_good_powInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb 1 k (by omega)
  obtain ⟨K2, hK2, s2⟩ := exists_good_specInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb hMlo 1 2 k
    (by omega) (by omega)
  obtain ⟨K3, hK3, s1⟩ := exists_good_specInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb hMlo 1 1 k
    (by omega) (by omega)
  set T : ℝ := ∑ j, Ms j ^ 2 + 1
  have hT : 0 ≤ T := by positivity
  refine ⟨(1 + T) ^ 3 * (K0 + K1 + K2 + K3), by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨G0, hG0, h0⟩ := g0 ε ε hε hε
  obtain ⟨G1, hG1, h1⟩ := g1 ε ε hε hε
  obtain ⟨G2, hG2, h2⟩ := s2 ε ε hε hε le_rfl
  obtain ⟨G3, hG3, h3⟩ := s1 ε ε hε hε le_rfl
  have hTs : ∀ i : Fin (k + 2), ‖massShift (Ms i) ε‖ ≤ T := norm_massShift_le_T Ms hε.le hε1
  refine ⟨fun v => (1 + T) ^ 3 * (G0 v + G1 v + G2 v + G3 v), fun v => by
    have := hG0 v; have := hG1 v; have := hG2 v; have := hG3 v; positivity, ?_, ?_, ?_⟩
  · exact good_up hT (by norm_num) hK0 hG0 (by linarith)
      (fun v => by have := hG1 v; have := hG2 v; have := hG3 v; linarith)
      (h0 T hT Ms (fun _ => ε) hMs (fun _ => le_rfl) (fun i _ => hTs i))
  · exact good_up hT (by norm_num) hK1 hG1 (by linarith)
      (fun v => by have := hG0 v; have := hG2 v; have := hG3 v; linarith)
      (h1 T hT Ms (fun _ => ε) hMs (fun _ => le_rfl) (fun i _ => hTs i))
  · intro f x hx
    have hsp : ∀ i : Fin 1, Mlo ≤ (![P.mass f] : Fin 1 → ℝ) i := fun i => by
      fin_cases i; simpa using hf f
    have hxs : ∀ i : Fin 1, (![x] : Fin 1 → ℝ) i ∈ Ioo (0 : ℝ) 1 := fun i => by
      fin_cases i; simpa using hx
    rw [asmSpec_undV, asmSpec_undV]
    exact ⟨good_up hT (by norm_num) hK3 hG3 (by linarith)
        (fun v => by have := hG0 v; have := hG1 v; have := hG2 v; linarith)
        (h3 T hT Ms (fun _ => ε) hMs (fun _ => le_rfl) (fun i _ => hTs i) _ _ hsp hxs),
      good_up hT (by norm_num) hK2 hG2 (by linarith)
        (fun v => by have := hG0 v; have := hG1 v; have := hG3 v; linarith)
        (h2 T hT Ms (fun _ => ε) hMs (fun _ => le_rfl) (fun i _ => hTs i) _ _ hsp hxs)⟩

theorem tendsto_undV_pow {k : ℕ} (j : ℕ) (hjk : j ≤ k) (Ms : Fin (k + 2) → ℝ)
    (hMs : ∀ i, M₀ ≤ Ms i) :
    Tendsto (fun ε => energyFirstIntegral (asmPow (undV N m Ms p' p) j ε)) (𝓝[>] 0)
      (𝓝 (powLimit α N m p' p j Ms)) :=
  tendsto_efi_powInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb tendsto_id j k hjk Ms
    (fun ε _ => ε) hMs (fun _ => tendsto_id)

theorem tendsto_undV_spec {k : ℕ} (j : ℕ) (hjk : j ≤ k) (Ms : Fin (k + 2) → ℝ)
    (hMs : ∀ i, M₀ ≤ Ms i) {M x : ℝ} (hM : M₀ ≤ M) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => energyFirstIntegral (asmSpec (undV N m Ms p' p) j M x ε)) (𝓝[>] 0)
      (𝓝 (specLimit α N m p' p j 1 Ms ![M] ![x])) := by
  simp only [asmSpec_undV]
  exact tendsto_efi_specInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb tendsto_id j 1 k hjk Ms
    (fun ε _ => ε) ![M] ![x] hMs (fun i => by fin_cases i; simpa using hM)
    (fun i => by fin_cases i; simpa using hx) (fun _ => tendsto_id)

end Bounds

/-! ### The doubled vertex -/

/-- The vertex with the line `d` doubled and all prescriptions `ε`. -/
noncomputable def dblV (N : (Fin 4 → ℝ) → ℂ) (m : ℝ) {k : ℕ} (Ms : Fin (k + 2) → ℝ) (d : Fin 2)
    (p' p : Fin 4 → ℝ) (ε : ℝ) (ℓ : Fin 4 → ℝ) : ℂ :=
  dblProdIntegrand N m Ms (fun _ => ε) ε d p' p ℓ

theorem asmPow_dblV (N : (Fin 4 → ℝ) → ℂ) (m : ℝ) {k : ℕ} (Ms : Fin (k + 2) → ℝ) (d : Fin 2)
    (p' p : Fin 4 → ℝ) (j : ℕ) (ε : ℝ) :
    asmPow (dblV N m Ms d p' p) j ε = dblPowInt N m j Ms (fun _ => ε) ε d p' p := rfl

theorem asmSpec_dblV (N : (Fin 4 → ℝ) → ℂ) (m : ℝ) {k : ℕ} (Ms : Fin (k + 2) → ℝ)
    (d : Fin 2) (p' p : Fin 4 → ℝ) (j : ℕ) (M x ε : ℝ) :
    asmSpec (dblV N m Ms d p' p) j M x ε =
      dblSpecInt N m j Ms (fun _ => ε) ![M] ![x] ε d p' p := by
  funext ℓ
  simp only [asmSpec, dblSpecInt, Fin.prod_univ_one, Matrix.cons_val_zero]
  rfl

theorem measurable_dblV (hNc : Continuous N) (m : ℝ) {k : ℕ} (Ms : Fin (k + 2) → ℝ)
    (d : Fin 2) (p' p : Fin 4 → ℝ) (ε : ℝ) : Measurable (dblV N m Ms d p' p ε) := by
  have hD : ∀ (M e : ℝ) (c : Fin 4 → ℝ), Measurable fun ℓ : Fin 4 → ℝ => denom M e (c + ℓ) :=
    fun M e c => (continuous_denom_joint continuous_const continuous_const
      (continuous_const.add continuous_id)).measurable
  have hD0 : ∀ (M e : ℝ), Measurable fun ℓ : Fin 4 → ℝ => denom M e ℓ := fun M e =>
    (continuous_denom_joint continuous_const continuous_const continuous_id).measurable
  have hd : Measurable fun ℓ : Fin 4 → ℝ => denom m ε (dblMom d p' p ℓ) := by
    unfold dblMom
    split_ifs
    · exact hD m ε p
    · exact hD m ε p'
  unfold dblV dblProdIntegrand
  exact hNc.measurable.mul ((((hD m ε p').mul (hD m ε p)).mul hd).inv.mul
    (Finset.measurable_prod _ fun j _ => (hD0 _ _).inv))

section DblBounds

variable (hm : 0 < m) (hM₀ : 0 < M₀) (hp' : Minkowski.dot p' p' = -m ^ 2)
  (hp : Minkowski.dot p p = -m ^ 2) (hp0' : 0 < p' 0) (hp0 : 0 < p 0) (hNc : Continuous N)
  (hNq : ∀ v : Fin 3 → ℝ, ∃ β γ : ℂ, ∀ t : ℝ,
    N (Fin.cons t v : Fin 4 → ℝ) = α * (t : ℂ) ^ 2 + β * t + γ)
  (hNb : ∀ ℓ, ‖N ℓ‖ ≤ CN * (1 + ‖ℓ‖) ^ 2)
include hm hM₀ hp' hp hp0' hp0 hNc hNq hNb

/-- **The undoubled vertex satisfies the hypothesis of the assembly**, for at least four
photon-type denominators of masses `≥ M₀` and flavour masses `≥ M_lo ≥ M₀`. -/
theorem asmGood_dblV (d : Fin 2) {k : ℕ} (hk : 2 ≤ k) (Ms : Fin (k + 2) → ℝ) (hMs : ∀ i, M₀ ≤ Ms i)
    (P : Params) {Mlo : ℝ} (hMlo : M₀ ≤ Mlo) (hf : ∀ f, Mlo ≤ P.mass f) :
    ∃ C : ℝ, 0 ≤ C ∧ AsmGood P (dblV N m Ms d p' p) C := by
  obtain ⟨K0, hK0, g0⟩ := exists_good_dblPowInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb d 0 k (by omega)
  obtain ⟨K1, hK1, g1⟩ := exists_good_dblPowInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb d 1 k (by omega)
  obtain ⟨K2, hK2, s2⟩ := exists_good_dblSpecInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb d hMlo 1 2 k
    (by omega) (by omega)
  obtain ⟨K3, hK3, s1⟩ := exists_good_dblSpecInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb d hMlo 1 1 k
    (by omega) (by omega)
  set T : ℝ := ∑ j, Ms j ^ 2 + 1
  have hT : 0 ≤ T := by positivity
  refine ⟨(1 + T) ^ 3 * (K0 + K1 + K2 + K3), by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨G0, hG0, h0⟩ := g0 ε ε hε hε
  obtain ⟨G1, hG1, h1⟩ := g1 ε ε hε hε
  obtain ⟨G2, hG2, h2⟩ := s2 ε ε hε hε le_rfl
  obtain ⟨G3, hG3, h3⟩ := s1 ε ε hε hε le_rfl
  have hTs : ∀ i : Fin (k + 2), ‖massShift (Ms i) ε‖ ≤ T := norm_massShift_le_T Ms hε.le hε1
  refine ⟨fun v => (1 + T) ^ 3 * (G0 v + G1 v + G2 v + G3 v), fun v => by
    have := hG0 v; have := hG1 v; have := hG2 v; have := hG3 v; positivity, ?_, ?_, ?_⟩
  · exact good_up hT (by norm_num) hK0 hG0 (by linarith)
      (fun v => by have := hG1 v; have := hG2 v; have := hG3 v; linarith)
      (h0 T hT Ms (fun _ => ε) hMs (fun _ => le_rfl) (fun i _ => hTs i))
  · exact good_up hT (by norm_num) hK1 hG1 (by linarith)
      (fun v => by have := hG0 v; have := hG2 v; have := hG3 v; linarith)
      (h1 T hT Ms (fun _ => ε) hMs (fun _ => le_rfl) (fun i _ => hTs i))
  · intro f x hx
    have hsp : ∀ i : Fin 1, Mlo ≤ (![P.mass f] : Fin 1 → ℝ) i := fun i => by
      fin_cases i; simpa using hf f
    have hxs : ∀ i : Fin 1, (![x] : Fin 1 → ℝ) i ∈ Ioo (0 : ℝ) 1 := fun i => by
      fin_cases i; simpa using hx
    rw [asmSpec_dblV, asmSpec_dblV]
    exact ⟨good_up hT (by norm_num) hK3 hG3 (by linarith)
        (fun v => by have := hG0 v; have := hG1 v; have := hG2 v; linarith)
        (h3 T hT Ms (fun _ => ε) hMs (fun _ => le_rfl) (fun i _ => hTs i) _ _ hsp hxs),
      good_up hT (by norm_num) hK2 hG2 (by linarith)
        (fun v => by have := hG0 v; have := hG1 v; have := hG3 v; linarith)
        (h2 T hT Ms (fun _ => ε) hMs (fun _ => le_rfl) (fun i _ => hTs i) _ _ hsp hxs)⟩

theorem tendsto_dblV_pow (d : Fin 2) {k : ℕ} (j : ℕ) (hjk : j ≤ k) (Ms : Fin (k + 2) → ℝ)
    (hMs : ∀ i, M₀ ≤ Ms i) :
    Tendsto (fun ε => energyFirstIntegral (asmPow (dblV N m Ms d p' p) j ε)) (𝓝[>] 0)
      (𝓝 (dblPowLimit α N m d p' p j Ms)) :=
  tendsto_efi_dblPowInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb d tendsto_id j k hjk Ms
    (fun ε _ => ε) hMs (fun _ => tendsto_id)

theorem tendsto_dblV_spec (d : Fin 2) {k : ℕ} (j : ℕ) (hjk : j ≤ k) (Ms : Fin (k + 2) → ℝ)
    (hMs : ∀ i, M₀ ≤ Ms i) {M x : ℝ} (hM : M₀ ≤ M) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => energyFirstIntegral (asmSpec (dblV N m Ms d p' p) j M x ε)) (𝓝[>] 0)
      (𝓝 (dblSpecLimit α N m d p' p j 1 Ms ![M] ![x])) := by
  simp only [asmSpec_dblV]
  exact tendsto_efi_dblSpecInt hm hM₀ hp' hp hp0' hp0 hNc hNq hNb d tendsto_id j 1 k hjk Ms
    (fun ε _ => ε) ![M] ![x] hMs (fun i => by fin_cases i; simpa using hM)
    (fun i => by fin_cases i; simpa using hx) (fun _ => tendsto_id)

end DblBounds

end QED.ChainProof.CtLoB

end
