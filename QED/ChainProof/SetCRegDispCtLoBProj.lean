/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispCtLoBNest
public import QED.ChainProof.SetCRegDispCtLoBCO
public import QED.TwoLoop.VPHalfAtAssemblyProj
public import QED.ChainProof.SetCLimCtCB01Num

/-!
# The classes `CB0`, `CB1` at fixed `ε`: the Pauli projection of the outer integrand

Helper level for the mass part `QED.ChainProof.SetCRegDisp.CBLoBEq` of set (c), layer 4. The
outer integrand `outerF P (cbOuter …)` of `QED/ChainProof/SetCRegDispCtLoBNest.lean` is the
one-loop vertex chain with the inserted line `L_d` and the photon factor
`d(k)² ((A k² + B) g - A k k)`, `A = i Π̂_ε(k²)`, `B = ε S_ε(k²)` (`outerF_cbOuter`,
`cbPhot_eq`). At `δ₂ = 0` the inserted line is `-δ_m m (D⁻¹ + iε D⁻²) + 2m δ_m m A D⁻²`
(`QED.ChainProof.SetCPauli.CB01.cbLine_self`), so its Pauli projection (`cbPO`) is a combination
of the undoubled chain `undChain` (identity on the line `d`), of `pauliChain` over the doubled
denominator, and of the longitudinal parts: the one of `pauliChain` vanishes exactly
(`QED.TwoLoop.VPUnitNested.pauliNum_longitudinal`), the one of `undChain` is reduced by the Ward
identity on the other line (`pauliNum_longitudinal_in`, `pauliNum_longitudinal_out`).

* `cbOuterC_eq`: the constant of the outer factor is `-i` times the vertex-chain constant;
* `outerF_cbOuter`, `cbPhot_eq`, `cbPO_eq_chain`;
* **`cbPO_zero`**, **`cbPO_one`**: the Pauli projection of the outer integrand of `CB1`
  (`d = 0`), `CB0` (`d = 1`) in closed form.
-/

@[expose] public section

open Complex Matrix MeasureTheory Set

namespace QED.ChainProof.CtLoB

open QED.WickModel QED.OneLoop QED.Dirac
open QED.ChainProof.HCSide (nestedF outerF)
open QED.ChainProof.SetCPauli.CB01 (cbAmp cbLine cbLine_self cbLine_ne)
open QED.TwoLoop.VPUnitNested QED.TwoLoop.Insertion QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPHalfAtAssembly (vpT sandwich_vpT photonScalar_neg)
open QED.TwoLoop.VPHalfAt (vpLoopEps vpExtraEps)
open QED.ChainProof.SetCPauli (mergeY mergeC)
open QED.TwoLoop.Bridge (propDenom electronNumerator)

theorem sum4_swap_pairs (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ a, ∑ c, ∑ e, ∑ b, F a b c e :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]

theorem sum4_reorder (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ e, ∑ c, ∑ a, ∑ b, F a b c e :=
  (sum4_swap_pairs F).trans Finset.sum_comm

theorem cbOuterC_eq (P : Params) : cbOuterC P = -I * chainC P.e := by
  unfold cbOuterC chainC
  simp only [one_div, Complex.inv_I]
  ring_nf
  rw [show I ^ 9 = (I ^ 2) ^ 4 * I by ring, show I ^ 7 = (I ^ 2) ^ 3 * I by ring, Complex.I_sq]
  ring

/-- The photon factor of the outer chain: the propagators sandwiching `vpT`. -/
noncomputable def cbPhot (P : Params) (A B : ℂ) (k : Fin 4 → ℝ) (ν ρ : Fin 4) : ℂ :=
  ∑ a, ∑ b, photonPropagator P.mγ P.Λ P.ε k ρ a * vpT A B k a b *
    photonPropagator P.mγ P.Λ P.ε (-k) ν b

theorem outerF_cbOuter (P : Params) (d : Fin 2) (p' p : Fin 4 → ℝ) (α β μ : Fin 4)
    (k : Fin 4 → ℝ) :
    outerF P (cbOuter P d p' p α β μ) k =
      -I * vertexChain P.e μ (cbLine P d 1 (p' + k)) (cbLine P d 0 (p + k))
        (cbPhot P (I * vpLoopEps P P.ε (Minkowski.dot k k))
          ((P.ε : ℂ) * vpExtraEps P P.ε (Minkowski.dot k k)) k) α β := by
  unfold outerF cbOuter vertexChain cbPhot
  rw [cbOuterC_eq]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_reorder]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  unfold chainC
  ring

theorem cbPhot_eq (P : Params) (A B : ℂ) (k : Fin 4 → ℝ) :
    cbPhot P A B k = fun ν ρ =>
      (photonScalar P.mγ P.Λ P.ε k ^ 2 * (A * (Minkowski.dot k k : ℂ) + B)) * gPhoton ν ρ +
        (-(photonScalar P.mγ P.Λ P.ε k ^ 2 * A)) *
          (((Minkowski.lower k ν : ℝ) : ℂ) * ((Minkowski.lower k ρ : ℝ) : ℂ)) := by
  funext ν ρ
  rw [cbPhot, sandwich_vpT]
  have hg : gPhoton ρ ν = gPhoton ν ρ := by
    simp only [gPhoton, Minkowski.metric_symm]
  rw [hg]
  ring

theorem mergeY_of_zero {P : Params} (hδ : P.δ₂ = 0) (k : Fin 4 → ℝ) :
    mergeY P.m P.δ₂ P.δm k = (-((P.δm * P.m : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simp [mergeY, hδ]

/-- The Pauli projection of the matrix of outer integrands. -/
noncomputable def cbPO (P : Params) (d : Fin 2) (p' p k : Fin 4 → ℝ) : ℂ :=
  pauliNum P.m p' p (fun μ => Matrix.of fun α β => outerF P (cbOuter P d p' p α β μ) k)

theorem cbPO_eq_chain (P : Params) (d : Fin 2) (p' p k : Fin 4 → ℝ) :
    cbPO P d p' p k = -I * pauliNum P.m p' p (fun μ =>
      vertexChain P.e μ (cbLine P d 1 (p' + k)) (cbLine P d 0 (p + k))
        (cbPhot P (I * vpLoopEps P P.ε (Minkowski.dot k k))
          ((P.ε : ℂ) * vpExtraEps P P.ε (Minkowski.dot k k)) k)) := by
  rw [cbPO, ← QED.TwoLoop.PauliZeroLimit.pauliNum_smul]
  congr 1
  funext μ
  ext α β
  rw [Matrix.of_apply, outerF_cbOuter, Matrix.smul_apply, smul_eq_mul]

/-- **The Pauli projection of the outer integrand of `CB1`** (`d = 0`, insertion on the incoming
line) at `δ₂ = 0`, `ε > 0`, for on-shell momenta with `q² > 0`. -/
theorem cbPO_zero {P : Params} (hε : 0 < P.ε) (hδ : P.δ₂ = 0) (hm : P.m ≠ 0) {p' p : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -P.m ^ 2) (hp : Minkowski.dot p p = -P.m ^ 2)
    (hq : 0 < Minkowski.dot (p' - p) (p' - p)) (k : Fin 4 → ℝ) :
    cbPO P 0 p' p k =
      -I * ((propDenom P.m P.ε (p' + k))⁻¹ *
        (((propDenom P.m P.ε (p + k))⁻¹ +
            (P.ε : ℂ) * I * ((propDenom P.m P.ε (p + k))⁻¹ * (propDenom P.m P.ε (p + k))⁻¹)) *
          (-((P.δm * P.m : ℝ) : ℂ)) *
          (photonScalar P.mγ P.Λ P.ε k ^ 2 * (I * vpLoopEps P P.ε (Minkowski.dot k k) *
              (Minkowski.dot k k : ℂ) + (P.ε : ℂ) * vpExtraEps P P.ε (Minkowski.dot k k)) *
              undChain P.e P.m 0 p' p k -
            photonScalar P.mγ P.Λ P.ε k ^ 2 * (I * vpLoopEps P P.ε (Minkowski.dot k k)) *
              (chainC P.e * ((Minkowski.dot (p' + k) (p' + k) + P.m ^ 2 : ℝ) : ℂ) *
                pauliNum P.m p' p (fun μ => gamma μ * slash k))) +
        ((propDenom P.m P.ε (p + k))⁻¹ * (propDenom P.m P.ε (p + k))⁻¹) *
          mergeC P.m P.δ₂ P.δm *
          (photonScalar P.mγ P.Λ P.ε k ^ 2 * (I * vpLoopEps P P.ε (Minkowski.dot k k) *
              (Minkowski.dot k k : ℂ) + (P.ε : ℂ) * vpExtraEps P P.ε (Minkowski.dot k k)) *
            pauliChain P.e P.m p' p k))) := by
  rw [cbPO_eq_chain, cbLine_ne P (by decide : (1 : Fin 2) ≠ 0), cbLine_self P hε.ne' 0,
    cbPhot_eq, mergeY_of_zero hδ]
  simp only [vertexChain_smul_out, vertexChain_add_in, vertexChain_smul_in,
    vertexChain_add_photon, vertexChain_smul_photon, smul_add, smul_smul]
  simp only [QED.TwoLoop.PauliZeroLimit.pauliNum_add, QED.TwoLoop.PauliZeroLimit.pauliNum_smul]
  rw [pauliNum_longitudinal P.e hm hp' hp hq k, pauliNum_longitudinal_in P.e hp' p k]
  have hu : pauliNum P.m p' p (fun μ => vertexChain P.e μ (electronNumerator P.m (p' + k)) 1
      gPhoton) = undChain P.e P.m 0 p' p k := by
    simp [undChain]
  rw [hu, ← pauliChain]
  ring

/-- **The Pauli projection of the outer integrand of `CB0`** (`d = 1`, insertion on the outgoing
line) at `δ₂ = 0`, `ε > 0`, for on-shell momenta with `q² > 0`. -/
theorem cbPO_one {P : Params} (hε : 0 < P.ε) (hδ : P.δ₂ = 0) (hm : P.m ≠ 0) {p' p : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -P.m ^ 2) (hp : Minkowski.dot p p = -P.m ^ 2)
    (hq : 0 < Minkowski.dot (p' - p) (p' - p)) (k : Fin 4 → ℝ) :
    cbPO P 1 p' p k =
      -I * ((propDenom P.m P.ε (p + k))⁻¹ *
        (((propDenom P.m P.ε (p' + k))⁻¹ +
            (P.ε : ℂ) * I * ((propDenom P.m P.ε (p' + k))⁻¹ * (propDenom P.m P.ε (p' + k))⁻¹)) *
          (-((P.δm * P.m : ℝ) : ℂ)) *
          (photonScalar P.mγ P.Λ P.ε k ^ 2 * (I * vpLoopEps P P.ε (Minkowski.dot k k) *
              (Minkowski.dot k k : ℂ) + (P.ε : ℂ) * vpExtraEps P P.ε (Minkowski.dot k k)) *
              undChain P.e P.m 1 p' p k -
            photonScalar P.mγ P.Λ P.ε k ^ 2 * (I * vpLoopEps P P.ε (Minkowski.dot k k)) *
              (chainC P.e * ((Minkowski.dot (p + k) (p + k) + P.m ^ 2 : ℝ) : ℂ) *
                pauliNum P.m p' p (fun μ => slash k * gamma μ))) +
        ((propDenom P.m P.ε (p' + k))⁻¹ * (propDenom P.m P.ε (p' + k))⁻¹) *
          mergeC P.m P.δ₂ P.δm *
          (photonScalar P.mγ P.Λ P.ε k ^ 2 * (I * vpLoopEps P P.ε (Minkowski.dot k k) *
              (Minkowski.dot k k : ℂ) + (P.ε : ℂ) * vpExtraEps P P.ε (Minkowski.dot k k)) *
            pauliChain P.e P.m p' p k))) := by
  rw [cbPO_eq_chain, cbLine_ne P (by decide : (0 : Fin 2) ≠ 1), cbLine_self P hε.ne' 1,
    cbPhot_eq, mergeY_of_zero hδ]
  simp only [vertexChain_smul_in, vertexChain_add_out, vertexChain_smul_out,
    vertexChain_add_photon, vertexChain_smul_photon, smul_add, smul_smul]
  simp only [QED.TwoLoop.PauliZeroLimit.pauliNum_add, QED.TwoLoop.PauliZeroLimit.pauliNum_smul]
  rw [pauliNum_longitudinal P.e hm hp' hp hq k, pauliNum_longitudinal_out P.e hp p' k]
  have hu : pauliNum P.m p' p (fun μ => vertexChain P.e μ 1 (electronNumerator P.m (p + k))
      gPhoton) = undChain P.e P.m 1 p' p k := by
    simp [undChain]
  rw [hu, ← pauliChain]
  ring

end QED.ChainProof.CtLoB

end
