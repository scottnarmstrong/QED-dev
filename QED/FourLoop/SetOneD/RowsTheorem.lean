/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.RowsLimit
public import QED.GradedProof.WI2Final

/-!
# The polarization with a single closed loop without its vertex and kinetic counterterms

At fixed regulators the polarization with a single closed electron loop has the limit
`I (B + A₀ M₂ + e² (A₁ - d₂ A₀) M₁ + A₀² M₁₁) - e⁶ d₃ T` as `ε → 0⁺` (`quenched_limit`). Here `B` is
the sum of the 15 graphs without counterterm, `M₂`, `M₁` and `M₁₁` are the graphs with one or two
mass insertions, and `T` is the transverse tensor. `A₀` and `A₁` are the relative mass counterterm
minus the wave-function counterterm of the electron at the levels `0` and `1`, and `d₂` is the
wave-function counterterm of level `0`. The heavy copies carry the same relative counterterms, so an
insertion on a copy is proportional to the mass of the copy (`kinetic_unitMass`).

At light-like momentum the limit is `0`. So the level-`2` photon counterterm `d₃` subtracts the
value there (`photon_subtraction`).
-/

@[expose] public section
open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.OrderNine QED.PowerCounting
open QED.ChainPilot.KS (Physical)
open QED.Numerical.Level QED.FourLoop.Shares
open QED.ChainPilot.Marked.Coil.Panel

namespace QED.FourLoop.QuenchedLoop.Rows
noncomputable section

variable {X : Params} {D : Ct} {k : Fin 4 → ℝ} {μ ν : Fin 4}

/-- The mass counterterm minus the wave-function counterterm of the electron at level `0`. -/
def shiftZero (D : Ct) : ℝ := D.dm electron 0 - D.d₂ electron 0

/-- The mass counterterm minus the wave-function counterterm in the level-`1` share of group
I(d). -/
def shiftOne (X : Params) (D : Ct) : ℝ :=
  (quenchedShare X D).1.2.2 - (quenchedShare X D).1.2.1

/-- **The Ward identities** at the levels `0` and `1`. -/
theorem ward (hX : Physical X) (hD : lower X D) :
    D.d₁ electron 0 = D.d₂ electron 0 ∧ D.d₁ electron 1 = D.d₂ electron 1 := by
  have h := hX.toRegulated
  have hm : ∀ g, 0 < (flavors X).mass g := fun g =>
    h.hm.trans_le (DressedLoop.Flavour.mass_ge h g)
  obtain ⟨on1, ch1⟩ := (hD.2 1 le_rfl one_le_two).1 electron rfl
  obtain ⟨on2, ch2⟩ := (hD.2 2 one_le_two le_rfl).1 electron rfl
  have h1 := GradedProof.GEx2.sum_eq_zero_of_blocks leptonRep GradedProof.RPi4.leptonRep_idem _
    (DressedLoop.PolarizationValue.block_charge h)
  have h2 := GradedProof.GEx2.sum_eq_zero_of_blocks leptonRep GradedProof.RPi4.leptonRep_idem _
    (DressedLoop.PolarizationValue.block_mass h)
  exact ⟨GradedProof.d₁_eq_d₂_zero' X (flavors X) D electron h.he (hm _) h.hγ h.hΛ on1 ch1,
    GradedProof.WI2.d₁_eq_d₂_one' X (flavors X) D electron h.he hm h.hγ h.hΛ h1 h2 on1 ch1 on2 ch2⟩

/-- **The level-`0` shift of the relative mass**, as an integral over the photon pair of the
regulator. -/
theorem shiftZero_eq (hX : Physical X) (hD : lower X D) :
    X.e ^ 2 * shiftZero D = GradedProof.RPi4.ctPair X.e X.m X.mγ X.Λ :=
  GradedProof.RPi4.sq_mul_dm_sub_d₂_eq_ctPair (Φ := flavors X) (f := electron) hX.toRegulated.hm
    hX.toRegulated.hγ hX.toRegulated.hΛ ((hD.2 1 le_rfl one_le_two).1 electron rfl).1

/-- **The level-`1` shift**: that of the counterterms, minus the part of group I(c). -/
theorem shiftOne_eq (hX : Physical X) (hD : lower X D) :
    shiftOne X D = D.dm electron 1 - D.d₂ electron 1 +
      Solitary.integralOf X (Solitary.valueShift X) / (32 * Real.pi ^ 4) := by
  rw [shiftOne, (share_reading hX hD).1]
  simp only [wholeShare, triple, Solitary.portion, Prod.snd_sub, Prod.fst_sub]
  ring

/-- The vertex and the wave-function part of the share of group I(d) are equal. -/
theorem share_ward (hX : Physical X) (hD : lower X D) :
    (quenchedShare X D).1.1 = (quenchedShare X D).1.2.1 := by
  rw [(share_reading hX hD).1]
  simp [wholeShare, triple, Solitary.portion, (ward hX hD).2]

/-- The level-`2` photon counterterm enters only through the tree. -/
theorem quenched_tree (P : Params) (E : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationSelPart P (flavors P) E QuenchedSel 3 k μ ν =
      vacuumPolarizationSelPart P (flavors P) (cleared E 2) QuenchedSel 3 k μ ν -
        ((P.e ^ 6 * E.d₃ 2 : ℝ) : ℂ) * GradedProof.VP2.vpT k μ ν := by
  have ha : Agree E (cleared E 2) 2 := below_symm (below E 2 0)
  have h₁ := Shares.difference quenched_proper (j := 0) (by decide) trees_photon P (flavors P) ha
    ![] ![] ![k,-k] ![] ![] ![μ,ν]
  have h₂ := photon_plus P (flavors P) _ _ (k := 1) ha k μ ν
  have h₃ : (cleared E 2).d₃ 2 = 0 := by simp [cleared, replaceAt, Counterterms.withLevel]
  simp only [vacuumPolarizationPart, GradedProof.GEx2.vpT, h₃, Nat.reduceAdd, Nat.reduceMul] at h₂
  have h₄ := congrArg (fun z => (1 / I) * z) h₁
  simp only [mul_sub, Nat.add_zero] at h₄
  simp only [vacuumPolarizationSelPart, GradedProof.VP2.vpT]
  push_cast at h₂ ⊢
  linear_combination h₄ + h₂

/-- The graphs of the polarization in the limit: those without counterterm, and those with one or
two mass insertions. -/
def loopSum (X : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  bareSum X k μ ν + (shiftZero D : ℂ) * massTwo X k μ ν +
    ((X.e ^ 2 * (shiftOne X D - D.d₂ electron 0 * shiftZero D) : ℝ) : ℂ) * massOne X k μ ν +
      (shiftZero D : ℂ) ^ 2 * massTwice X k μ ν

/-- **The prescription limit of the polarization with a single closed loop**, at external energy
below the electron mass. -/
theorem quenched_limit (hX : Physical X) (hD : lower X D) (hk : |k 0| < X.m) :
    Tendsto (fun ε => quenchedPolarization X D ε k μ ν) (𝓝[>] 0)
      (𝓝 (I * loopSum X D k μ ν -
        ((X.e ^ 6 * (quenchedShare X D).2 : ℝ) : ℂ) * GradedProof.VP2.vpT k μ ν)) := by
  set E := withPhotonShare D (quenchedShare X D) with hE
  have h0 : ∀ f, E.d₁ f 0 = D.d₁ f 0 ∧ E.d₂ f 0 = D.d₂ f 0 ∧ E.dm f 0 = D.dm f 0 := fun f => by
    simp [hE, withPhotonShare, Counterterms.withLevel]
  have h1 : ∀ f, E.d₁ f 1 = (quenchedShare X D).1.1 ∧ E.d₂ f 1 = (quenchedShare X D).1.2.1 ∧
      E.dm f 1 = (quenchedShare X D).1.2.2 := fun f => by
    simp [hE, withPhotonShare, Counterterms.withLevel]
  have h2 : E.d₃ 2 = (quenchedShare X D).2 := by
    simp [hE, withPhotonShare, Counterterms.withLevel]
  have hu : Uniform (flavors X) (cleared E 2) 3 := by
    have hU : Uniform (flavors X) E 2 := DressedLoop.Nest.uniform_share hD _ _
    intro f j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj
    · simp [cleared, replaceAt, Counterterms.withLevel]
    · have hn : j ≠ 2 := by omega
      simpa [cleared, replaceAt, Counterterms.withLevel, hn] using hU f j hj
  obtain ⟨w0, -⟩ := ward hX hD
  have hl := rows_limit (E := E) (k := k) (μ := μ) (ν := ν) hX.toRegulated hu
    (by rw [(h0 _).1, (h0 _).2.1, w0]) (by rw [(h1 _).1, (h1 _).2.1, share_ward hX hD]) hk
  rw [(h0 _).2.1, (h0 _).2.2, (h1 _).2.1, (h1 _).2.2] at hl
  refine ((hl.sub_const _).congr fun ε => ?_)
  rw [← h2]
  exact (quenched_tree { X with ε } E k μ ν).symm

/-- **The value at spacelike momentum**: `regulatedPol` is the transverse component of the explicit
limit, in units of `e⁶ / (64 π⁶)` times the squared momentum. -/
theorem regulatedPol_eq_loopSum (hX : Physical X) {K : ℝ} :
    regulatedPol X (K / X.m ^ 2) =
      (I * loopSum X (someLower X) (ChainProof.SetANestedAt.spVec K) 2 2 -
        ((X.e ^ 6 * (quenchedShare X (someLower X)).2 : ℝ) : ℂ) *
          GradedProof.VP2.vpT (ChainProof.SetANestedAt.spVec K) 2 2).re /
        (X.e ^ 6 / (64 * Real.pi ^ 6) * K) := by
  have hm := hX.toRegulated.hm
  have hk : |ChainProof.SetANestedAt.spVec K 0| < X.m := by
    simpa [ChainProof.SetANestedAt.spVec] using hm
  have hK : X.m ^ 2 * (K / X.m ^ 2) = K := mul_div_cancel₀ K (pow_ne_zero 2 hm.ne')
  rw [regulatedPol, hK]
  exact (((Complex.continuous_re.tendsto _).comp
    (quenched_limit hX (someLower_spec hX.toRegulated) hk)).div_const _).limUnder_eq

/-- **The photon counterterm subtracts the value at zero momentum**: at light-like momentum it
cancels the graphs with a closed loop. -/
theorem photon_subtraction (hX : Physical X) (hD : lower X D) (hk : |k 0| < X.m)
    (h0 : Minkowski.dot k k = 0) :
    ((X.e ^ 6 * (quenchedShare X D).2 : ℝ) : ℂ) * GradedProof.VP2.vpT k μ ν =
      I * loopSum X D k μ ν := by
  have h : Tendsto (fun ε => quenchedPolarization X D ε k μ ν) (𝓝[>] 0) (𝓝 0) :=
    ((isQuenchedVPShareOnShell_iff hX hD _).mpr rfl).2 k h0 μ ν
  exact (sub_eq_zero.mp (tendsto_nhds_unique (quenched_limit hX hD hk) h)).symm

end
end QED.FourLoop.QuenchedLoop.Rows
end
