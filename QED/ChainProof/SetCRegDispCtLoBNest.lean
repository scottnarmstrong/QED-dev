/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispShellNest
public import QED.ChainProof.SetCLimCtCB01Amp

/-!
# The classes `CB0`, `CB1` at fixed `ε`: nested equals joint

Helper level for the mass part `QED.ChainProof.SetCRegDisp.CBLoBEq` of set (c), layer 4. The
amplitude `QED.ChainProof.SetCPauli.CB01.cbAmp` of the classes `CB0`, `CB1` (the one-loop vertex
with a `fermionCt` insertion on the open line `d` and a fermion loop on its photon line) is, after
the shift `λ₀ ↦ λ₀ + λ₁` of the loop momentum, the two-loop integrand
`QED.ChainProof.HCSide.nestedF` with the outer factor `cbOuter`: the open chain
`γ^{l₀} L₁(p' + k) γ^μ L₀(p + k) γ^{l₃}` (`L_d` the inserted line `S̃ X S̃`, `L_i = S̃` otherwise)
contracted with the photon propagators `D(k)_{l₀ρ}`, `D(-k)_{l₃σ}` and the constants.

* `cbAmp_shift`: the flavour sum of `(2π)⁻⁸ cbAmp` at the shifted momenta is `nestedF`;
* `continuous_cbOuter`, `decaysLike_cbOuter` (at `δ₂ = 0`, where the insertion is the constant
  `δ_m m`): the hypotheses of `QED.ChainProof.SetCRegDisp.jointEnergyFirstIntegral_nestedF_eight`;
* **`jointEFI_cbAmp_eq_outerF`**: if the flavour sum of `(2π)⁻⁸ cbAmp` is jointly integrable
  (both stages), its joint energy-first integral is the energy-first integral of
  `outerF P (cbOuter …)`, `∑_{ρσ} cbOuter(k)_{ρσ} (i Π̂_ε(k²)(k² g - k k) + ε S_ε(k²) g)_{ρσ}`,
  which is integrable in both stages.
-/

@[expose] public section

open Complex MeasureTheory Set

namespace QED.ChainProof.CtLoB

open QED.WickModel QED.OneLoop
open QED.TwoLoop.NestedVPFubiniBound (DecaysLike)
open QED.ChainProof.HCSide (nestedF outerF)
open QED.ChainProof.SetCPauli.CB01 (cbAmp cbLine)
open QED.TwoLoop.VPUnitNested (EFInt)

/-- The constant of the outer factor: `-(2π)⁻⁴ (ie)³ (-i) (1/i)⁵`. -/
noncomputable def cbOuterC (P : Params) : ℂ :=
  -(((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ * (I * P.e) ^ 3 * (-I) * (1 / I) ^ 5

/-- **The outer factor of `CB0` (`d = 1`), `CB1` (`d = 0`)** at the photon momentum `k`, for the
Lorentz indices `ρ, σ` of the two ends of the inserted fermion loop. -/
noncomputable def cbOuter (P : Params) (d : Fin 2) (p' p : Fin 4 → ℝ) (α β μ : Fin 4)
    (k : Fin 4 → ℝ) (ρ σ : Fin 4) : ℂ :=
  cbOuterC P * ∑ l0 : Fin 4, ∑ l3 : Fin 4,
    (Dirac.gamma l0 * cbLine P d 1 (p' + k) * Dirac.gamma μ * cbLine P d 0 (p + k) *
        Dirac.gamma l3) α β *
      photonPropagator P.mγ P.Λ P.ε k l0 ρ * photonPropagator P.mγ P.Λ P.ε (-k) l3 σ

/-- The shift `λ₀ ↦ λ₀ + λ₁`. -/
def cbNestMat : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

theorem isUnit_det_cbNestMat : IsUnit cbNestMat.det := by
  rw [Matrix.det_fin_two]
  simp [cbNestMat]

theorem cbNestMat_act (ℓ : Fin 2 → Fin 4 → ℝ) :
    ((fun s => ∑ r, cbNestMat s r • ℓ r) + (0 : Fin 2 → Fin 4 → ℝ)) 0 = ℓ 0 + ℓ 1 ∧
      ((fun s => ∑ r, cbNestMat s r • ℓ r) + (0 : Fin 2 → Fin 4 → ℝ)) 1 = ℓ 1 := by
  simp [cbNestMat, Fin.sum_univ_two]

/-- Five nested finite sums in another order. -/
theorem sum5_reorder (F : Fin 3 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ f, ∑ a, ∑ b, ∑ c, ∑ e, F f a b c e = ∑ c, ∑ e, ∑ f, ∑ a, ∑ b, F f a b c e := by
  have h4 : ∀ G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ,
      ∑ a, ∑ b, ∑ c, ∑ e, G a b c e = ∑ c, ∑ e, ∑ a, ∑ b, G a b c e := by
    intro G
    calc ∑ a, ∑ b, ∑ c, ∑ e, G a b c e = ∑ a, ∑ c, ∑ e, ∑ b, G a b c e :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ c, ∑ e, ∑ a, ∑ b, G a b c e := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
  calc ∑ f, ∑ a, ∑ b, ∑ c, ∑ e, F f a b c e = ∑ f, ∑ c, ∑ e, ∑ a, ∑ b, F f a b c e :=
        Finset.sum_congr rfl fun f _ => h4 (F f)
    _ = ∑ c, ∑ e, ∑ f, ∑ a, ∑ b, F f a b c e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]

/-- **The integrand factorizes**: at the shifted loop momenta `(λ₀ + λ₁, λ₁)`, the flavour sum of
`(2π)⁻⁸ cbAmp` is `nestedF P (cbOuter …)`. -/
theorem cbAmp_shift (P : Params) (d : Fin 2) (p' p : Fin 4 → ℝ) (α β μ : Fin 4)
    (ℓ : Fin 2 → Fin 4 → ℝ) :
    (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ * ∑ f : Fin 3, (P.loopCoeff f : ℂ) *
        cbAmp P f d p' p α β μ ((fun s => ∑ r, cbNestMat s r • ℓ r) + 0) =
      nestedF P (cbOuter P d p' p α β μ) ℓ := by
  obtain ⟨h0, h1⟩ := cbNestMat_act ℓ
  unfold cbAmp nestedF cbOuter cbOuterC vacuumPolarizationIntegrand
  rw [h0, h1, add_sub_cancel_right]
  simp only [QED.TwoLoop.NestedVP.trace_rotate (electronPropagator _ P.ε (ℓ 0 + ℓ 1))]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum5_reorder]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  push_cast
  ring

/-! ### Continuity and decay of the outer factor at `δ₂ = 0` -/

/-- At `δ₂ = 0` the inserted line is `S̃ (δ_m m) S̃`. -/
theorem cbLine_of_δ₂ {P : Params} (hδ : P.δ₂ = 0) (d i : Fin 2) (q : Fin 4 → ℝ) :
    cbLine P d i q = if i = d then electronPropagator P.m P.ε q *
      (((P.δm * P.m : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * electronPropagator P.m P.ε q
    else electronPropagator P.m P.ε q := by
  simp [cbLine, QED.TwoLoop.Insertion.fermionCtMatrix, hδ]

theorem continuous_cbLine {P : Params} (hε : 0 < P.ε) (hδ : P.δ₂ = 0) (d i : Fin 2)
    (a : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    Continuous fun t => cbLine P d i (a + (Fin.cons t w : Fin 4 → ℝ)) := by
  have hk : Continuous fun t : ℝ => a + (Fin.cons t w : Fin 4 → ℝ) :=
    continuous_const.add (Continuous.finCons (A := fun _ : Fin 4 => ℝ) continuous_id
      continuous_const)
  have hS := QED.TwoLoop.NestedVPFubiniBound.continuous_electronPropagator P.m hε hk
  simp only [cbLine_of_δ₂ hδ]
  split_ifs
  · exact (hS.matrix_mul continuous_const).matrix_mul hS
  · exact hS

section MatrixNorm

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem decaysLike_shift_propagator (P : Params) (hε : 0 < P.ε) (a : Fin 4 → ℝ)
    (w : Fin 3 → ℝ) :
    DecaysLike (fun t => electronPropagator P.m P.ε (a + (Fin.cons t w : Fin 4 → ℝ))) 1 := by
  refine QED.TwoLoop.NestedVPFubiniBound.decaysLike_electronPropagator P.m hε _
    (abs_nonneg (a 0)) (by positivity : 0 ≤ ‖a‖ + ‖w‖) (fun t => ?_) (fun t i => ?_)
    (fun t => ?_)
  · simp only [Pi.add_apply, Fin.cons_zero]
    have := abs_sub_abs_le_abs_sub t (-a 0)
    rw [sub_neg_eq_add, abs_neg, add_comm] at this
    linarith
  · simp
  · refine (norm_add_le _ _).trans ?_
    have := QED.Integration.norm_finCons_le t w
    linarith

theorem decaysLike_cbLine {P : Params} (hε : 0 < P.ε) (hδ : P.δ₂ = 0) (d i : Fin 2)
    (a : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    DecaysLike (fun t => cbLine P d i (a + (Fin.cons t w : Fin 4 → ℝ))) 1 := by
  have hS := decaysLike_shift_propagator P hε a w
  simp only [cbLine_of_δ₂ hδ]
  split_ifs
  · exact ((hS.mul (DecaysLike.const _)).mul hS).mono (by norm_num)
  · exact hS

/-- **The outer factor decays like `(1 + |t|)⁻¹⁰`** (stated with the exponent `8`) in the photon
energy, at fixed `ε > 0`, `δ₂ = 0`, external momenta and spatial photon momentum `w`. -/
theorem decaysLike_cbOuter {P : Params} (hε : 0 < P.ε) (hδ : P.δ₂ = 0) (d : Fin 2)
    (p' p : Fin 4 → ℝ) (α β μ : Fin 4) (w : Fin 3 → ℝ) (ρ σ : Fin 4) :
    DecaysLike (fun t => cbOuter P d p' p α β μ (Fin.cons t w) ρ σ) 8 := by
  have hk := QED.TwoLoop.NestedVPFubiniBound.decaysLike_photonPropagator P.mγ P.Λ hε
    (fun t => (Fin.cons t w : Fin 4 → ℝ)) (fun t => by simp) (fun t i => by simp)
  have hk' := QED.TwoLoop.NestedVPFubiniBound.decaysLike_photonPropagator P.mγ P.Λ hε
    (fun t => -(Fin.cons t w : Fin 4 → ℝ)) (fun t => by simp) (fun t i => by simp)
  have h := (DecaysLike.const (cbOuterC P)).mul
    (DecaysLike.sum Finset.univ fun l0 _ => DecaysLike.sum Finset.univ fun l3 _ =>
      ((QED.TwoLoop.NestedVPFubiniBound.DecaysLike.apply
        ((((DecaysLike.const (Dirac.gamma l0)).mul (decaysLike_cbLine hε hδ d 1 p' w)).mul
          (DecaysLike.const (Dirac.gamma μ))).mul (decaysLike_cbLine hε hδ d 0 p w) |>.mul
            (DecaysLike.const (Dirac.gamma l3))) α β).mul (hk l0 ρ)).mul (hk' l3 σ))
  exact (h.congr fun t => rfl).mono (by norm_num)

end MatrixNorm

theorem continuous_cbOuter {P : Params} (hε : 0 < P.ε) (hδ : P.δ₂ = 0) (d : Fin 2)
    (p' p : Fin 4 → ℝ) (α β μ : Fin 4) (w : Fin 3 → ℝ) (ρ σ : Fin 4) :
    Continuous fun t => cbOuter P d p' p α β μ (Fin.cons t w) ρ σ := by
  have hk : Continuous fun t : ℝ => (Fin.cons t w : Fin 4 → ℝ) :=
    Continuous.finCons (A := fun _ : Fin 4 => ℝ) continuous_id continuous_const
  unfold cbOuter
  refine continuous_const.mul (continuous_finsetSum _ fun l0 _ =>
    continuous_finsetSum _ fun l3 _ => ?_)
  have hch : Continuous fun t => Dirac.gamma l0 * cbLine P d 1 (p' + Fin.cons t w) *
      Dirac.gamma μ * cbLine P d 0 (p + Fin.cons t w) * Dirac.gamma l3 :=
    (((continuous_const.matrix_mul (continuous_cbLine hε hδ d 1 p' w)).matrix_mul
      continuous_const).matrix_mul (continuous_cbLine hε hδ d 0 p w)).matrix_mul
      continuous_const
  exact (((continuous_apply β).comp ((continuous_apply α).comp hch)).mul
    (QED.TwoLoop.NestedVPFubiniBound.continuous_photonPropagator P.mγ P.Λ hε hk l0 ρ)).mul
      (QED.TwoLoop.NestedVPFubiniBound.continuous_photonPropagator P.mγ P.Λ hε hk.neg l3 σ)

/-! ### Nested equals joint -/

/-- **The classes `CB0`, `CB1` at fixed `ε`, nested equals joint**: for `m < M₁, M₂`, the
Pauli–Villars conditions, `ε > 0` and `δ₂ = 0`, if the flavour sum of `(2π)⁻⁸ cbAmp` is jointly
integrable then its joint energy-first integral is the energy-first integral of
`outerF P (cbOuter …)`, which is integrable in both stages. -/
theorem jointEFI_cbAmp_eq_outerF {P : Params} (hm : 0 < P.m) (hM₁ : P.m < P.M₁)
    (hM₂ : P.m < P.M₂) (hPV₁ : 1 + P.c₁ + P.c₂ = 0)
    (hPV₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0) (hε : 0 < P.ε) (hδ : P.δ₂ = 0)
    (d : Fin 2) (p' p : Fin 4 → ℝ) (α β μ : Fin 4)
    (hJ : QED.TwoLoop.jointEnergyFirstIntegrable 2 fun ℓ =>
      (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ *
        ∑ f : Fin 3, (P.loopCoeff f : ℂ) * cbAmp P f d p' p α β μ ℓ) :
    QED.TwoLoop.jointEnergyFirstIntegral 2 (fun ℓ => (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ *
        ∑ f : Fin 3, (P.loopCoeff f : ℂ) * cbAmp P f d p' p α β μ ℓ) =
        QED.OneLoop.energyFirstIntegral (outerF P (cbOuter P d p' p α β μ)) ∧
      EFInt (outerF P (cbOuter P d p' p α β μ)) := by
  have hF := QED.TwoLoop.NestedVP.jointEnergyFirstIntegrable_comp_matrix_add 2 _ cbNestMat
    isUnit_det_cbNestMat 0 hJ
  simp only [cbAmp_shift] at hF
  have hv : QED.TwoLoop.jointEnergyFirstIntegral 2 (fun ℓ =>
      (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ *
        ∑ f : Fin 3, (P.loopCoeff f : ℂ) * cbAmp P f d p' p α β μ ℓ) =
      QED.TwoLoop.jointEnergyFirstIntegral 2 (nestedF P (cbOuter P d p' p α β μ)) := by
    rw [← QED.TwoLoop.JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add 2 _
      cbNestMat isUnit_det_cbNestMat 0]
    simp only [cbAmp_shift]
  obtain ⟨h1, h2⟩ := QED.ChainProof.SetCRegDisp.jointEnergyFirstIntegral_nestedF_eight hm hM₁
    hM₂ hPV₁ hPV₂ hε _ (continuous_cbOuter hε hδ d p' p α β μ)
    (decaysLike_cbOuter hε hδ d p' p α β μ) hF
  exact ⟨hv.trans h1, h2⟩

end QED.ChainProof.CtLoB

end
