/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Nested.PhotonParameters
public import QED.FourLoop.Nested.Flavours

/-!
# Group I(d): the interface statements and the coefficient

This file proves that five statements about group I(d) together imply the group statement with the
coefficient `coefficientId` (`isOrderNinePartsLimit_Id_of_interfaces`):
* `NestedVertexStatement`: the group is the one-loop vertex with the polarization on its photon;
* `SpectrumStatement`: the spectral form of the polarization for `0 < ε ≤ 1`;
* `ValueStatement`: the limit `ε → 0+` of the polarization at spacelike momentum;
* `ParameterStatement`: the photon-parameter form with one integrable majorant;
* `FlavourStatement`: the two Pauli-Villars copies, and the bounds for unit mass.

The first two are proved in `QED.FourLoop.SetOneD.Reduced`, and `ValueStatement` as `valueStatement`
in `QED.FourLoop.SetOneD.ValueLimit`. The last two follow from the bounds `Copies.Remainders` at
electron mass one (`Copies.parameterGoal` and `Copies.flavourGoal` in
`QED.FourLoop.SetOneD.CopyTheorem`).

The polarization is measured in units of `(α/π)³`, momenta in units of the electron mass. It is
defined here by the limits themselves (`regulatedPol`, `decoupledPol`, `quenchedPol`). Whoever
proves the limits with explicit functions `R`, `S`, `T` obtains the group statement and the explicit
coefficient from `isOrderNinePartsLimit_Id_of_limits`.

The copies carry the relative counterterms of the electron. So a copy of squared mass `x` does not
contribute the function of the electron at `s / x` alone, but also terms with `log x` and
`(log x)²`. This is part of `FlavourStatement`, see `QED.FourLoop.Nested.Flavours`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine
open QED.ChainPilot.KS (Physical VertexValue)
open QED.FourLoop.DressedLoop (fermionRemoval)
open QED.FourLoop.Nested
open QED.ChainProof.SetANestedAt (spVec)
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.Chain.ChainB (photonVar_pos)
open scoped Real

namespace QED.FourLoop.QuenchedLoop

noncomputable section

/-! ### The polarization and its limits -/

open scoped Classical in
/-- Some counterterms renormalized through order `e⁴`, if there are any. -/
def someLower (X : Params) : Ct :=
  if h : ∃ D, lower X D then h.choose else ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩

theorem someLower_spec {X : Params} (hX : Regulated X) : lower X (someLower X) := by
  rw [someLower, dite_eq_left hX.lower_exists]
  exact hX.lower_exists.choose_spec

/-- **The polarization with a single closed loop at all regulators of `X`**, in units of `(α/π)³`,
at the momentum squared `s`, in units of the squared electron mass: the limit `ε → 0+` of its
transverse part. It is meaningful if the limit exists (`ValueStatement`). -/
def regulatedPol (X : Params) (s : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) fun ε => (quenchedPolarization X (someLower X) ε (spVec (X.m ^ 2 * s)) 2 2).re /
    (X.e ^ 6 / (64 * π ^ 6) * (X.m ^ 2 * s))

/-- **The polarization without photon regulators**: the limit of `regulatedPol` when the photon mass
tends to `0` and the photon cutoff to infinity, at the fermion regulators of `X`. -/
def decoupledPol (X : Params) (s : ℝ) : ℝ :=
  limUnder (𝓝[>] 0 ×ˢ atTop) fun p : ℝ × ℝ => regulatedPol (withPhoton X p.1 p.2) s

/-- **The polarization without regulators**: the limit of `decoupledPol` when the masses of the two
Pauli-Villars copies tend to infinity. -/
def quenchedPol (s : ℝ) : ℝ := limUnder fermionRemoval fun X => decoupledPol X s

/-- **The coefficient of group I(d)**: `∫₀¹ (1 - y) Π(y² / (1 - y)) dy` with `Π = quenchedPol`. -/
def coefficientId : ℝ := value quenchedPol

/-! ### The statements about the polarization at spacelike momentum -/

/-- **The value at spacelike momentum**, as a statement: for all counterterms renormalized through
order `e⁴`, the transverse component of the polarization has a limit as `ε → 0+`, and this is
`regulatedPol`. It is proved as `valueStatement` in ValueLimit.lean. -/
def ValueStatement : Prop := EuclideanLimit quenchedPolarization regulatedPol

/-- **The photon-parameter form**, as a statement: at fixed fermion regulators the polarization is
the integral of a density over the parameters of the two inner photons, with one integrable majorant
for all photon regulators and a growth `(1 + s) ^ r` with `r < 2`. `Copies.parameterGoal` in
CopyTheorem.lean proves it from the bounds `Copies.Remainders`. -/
def ParameterStatement : Prop :=
  ∀ X : Params, Regulated X → ParameterForm regulatedPol decoupledPol X

/-- **The flavours**, as a statement: the polarization without photon regulators is a function of
the electron, plus the two copies with the relative counterterms of the electron, and the three
functions of unit mass are bounded by `t ^ θ` with `0 < θ < 2`. `Copies.flavourGoal` in
CopyTheorem.lean proves it from the bounds `Copies.Remainders`. -/
def FlavourStatement : Prop := ∃ U : Fin 3 → ℝ → ℝ, FlavourForm decoupledPol U ∧ PowerBound U

/-! ### The limits are unique -/

theorem physical_withPhoton {X : Params} (hX : Regulated X) {a b : ℝ} (h0 : 0 < a) (h1 : a < X.m)
    (h2 : X.m < b) : Physical (withPhoton X a b) :=
  ⟨⟨hX.he, hX.hm, h0, hX.hm.trans h2, hX.h₁, hX.h₂, hX.ha, hX.hb⟩, h1.trans h2, by
    have := hX.hm
    change a < 2 * X.m
    linarith⟩

instance : fermionRemoval.NeBot := by
  refine forall_mem_nonempty_iff_neBot.mp fun t ht => ?_
  rw [fermionRemoval, mem_inf_principal, mem_comap] at ht
  obtain ⟨u, hu, ht⟩ := ht
  obtain ⟨N, hN⟩ := mem_atTop_sets.mp hu
  have h : Cutoffs OrderNine.unit fun X => X ∈ t := by
    refine ⟨N, fun M₁ M₂ c₁ c₂ h₁ h₂ hN₁ hN₂ ha hb => ⟨1, one_pos, 0, fun mγ Λ hγ hΛ _ _ => ?_⟩⟩
    exact ht (hN _ (le_min (hN₁.le.trans_eq (div_one _).symm) (hN₂.le.trans_eq (div_one _).symm)))
      ⟨one_ne_zero, one_pos, hγ, hΛ, h₁, h₂, ha, hb⟩
  exact h.witness one_pos

variable {R S : Params → ℝ → ℝ} {T : ℝ → ℝ} {X : Params} {s : ℝ}

theorem regulatedPol_eq (h : EuclideanLimit quenchedPolarization R) (hX : Physical X)
    (hs : 0 < s) : regulatedPol X s = R X s := by
  have hm := hX.hm
  have he := hX.he
  have hK : 0 < X.m ^ 2 * s := by positivity
  have h := h X _ hX (someLower_spec hX.toRegulated) _ hK
  have h' := ((Complex.continuous_re.tendsto _).comp h).div_const
    (X.e ^ 6 / (64 * π ^ 6) * (X.m ^ 2 * s))
  refine (h'.limUnder_eq).trans ?_
  rw [Complex.ofReal_re, mul_div_cancel_left₀ _ (pow_ne_zero 2 hm.ne')]
  field_simp

theorem decoupledPol_eq (h : EuclideanLimit quenchedPolarization R) (hR : PhotonLimit R S)
    (hX : Regulated X) (hs : 0 < s) : decoupledPol X s = S X s := by
  obtain ⟨_, _, _, _, hl⟩ := hR X hX
  refine ((hl s hs).congr' ?_).limUnder_eq
  filter_upwards [small_large hX.hm] with p hp
  exact (regulatedPol_eq h (physical_withPhoton hX hp.1 hp.2.1 hp.2.2) hs).symm

theorem quenchedPol_eq (h : EuclideanLimit quenchedPolarization R) (hR : PhotonLimit R S)
    (hS : FermionLimit S T) (hs : 0 < s) : quenchedPol s = T s := by
  have hreg : ∀ᶠ X in fermionRemoval, Regulated X := mem_inf_of_right (mem_principal_self _)
  exact ((hS.2 s hs).congr' (hreg.mono fun X hX => (decoupledPol_eq h hR hX hs).symm)).limUnder_eq

/-- The coefficient, for any functions `R`, `S`, `T` with the limits. -/
theorem coefficientId_eq (h : EuclideanLimit quenchedPolarization R) (hR : PhotonLimit R S)
    (hS : FermionLimit S T) : coefficientId = value T :=
  setIntegral_congr_fun measurableSet_Ioo fun y hy => by
    simp only [quenchedPol_eq h hR hS (photonVar_pos hy)]

/-! ### The group statement -/

/-- **The group statement for I(d) from explicit limits.** If group I(d) is the nested vertex, its
polarization has the spectral form and tends to `R` as `ε → 0+`, and `R` tends to `S` and `S` to `T`
with the bounds of `PhotonLimit` and `FermionLimit`, then group I(d) contributes
`∫₀¹ (1 - y) T(y² / (1 - y)) dy` to the coefficient of `(α/π)⁴`. -/
theorem isOrderNinePartsLimit_Id_of_limits (h₁ : NestedVertexStatement) (h₂ : SpectrumStatement)
    (h₃ : EuclideanLimit quenchedPolarization R) (hR : PhotonLimit R S) (hS : FermionLimit S T) :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) (value T) :=
  isOrderNinePartsLimit_Id_of_value fun _ he hm => vertexValue h₁ h₂ h₃ hR hS he hm

/-- **The group statement for I(d) from the five statements**, with the coefficient
`coefficientId`. -/
theorem isOrderNinePartsLimit_Id_of_interfaces (h₁ : NestedVertexStatement)
    (h₂ : SpectrumStatement) (h₃ : ValueStatement) (h₄ : ParameterStatement)
    (h₅ : FlavourStatement) :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) coefficientId := by
  obtain ⟨U, hU, hb⟩ := h₅
  have hR := photonLimit_of_parameterForm h₄
  have hS := fermionLimit_of_flavours hU hb
  rw [coefficientId_eq h₃ hR hS]
  exact isOrderNinePartsLimit_Id_of_limits h₁ h₂ h₃ hR hS

end

end QED.FourLoop.QuenchedLoop

end
