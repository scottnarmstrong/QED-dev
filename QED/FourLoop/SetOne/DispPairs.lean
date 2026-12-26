/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispCompute

/-!
# The photon denominators for a chain of arbitrary length
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
namespace QED.ChainPilot.Dispersion
noncomputable section


def floor (P : Params) := min P.m (min P.mγ P.Λ)

structure Positive (P : Params) : Prop where
  hm : 0 < P.m
  hγ : 0 < P.mγ
  hΛ : 0 < P.Λ

def masses (P : Params) : (n : ℕ) → Fin (2*n+2) → ℝ
  | 0 => ![P.mγ,P.Λ]
  | n+1 => Fin.append (masses P n) ![P.mγ,P.Λ]

def factor (P : Params) (n : ℕ) := (P.Λ^2-P.mγ^2)^(n+1)

theorem mass_product {A : Type} [CommMonoid A] (P : Params) (n : ℕ) (f : ℝ → A) :
    (∏ i, f (masses P n i)) = (f P.mγ * f P.Λ)^(n+1) := by
  induction n with
  | zero => simp [masses,Fin.prod_univ_two]
  | succ n ih =>
    rw [masses]
    change (∏ i : Fin ((2*n+2)+2), f (Fin.append (masses P n) ![P.mγ,P.Λ] i)) = _
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right,ih,Fin.prod_univ_two]
    conv_rhs => rw [pow_succ]
    rfl

theorem floor_mass (P : Params) (n : ℕ) (i : Fin (2*n+2)) :
    floor P ≤ masses P n i := by
  have hb (j : Fin 2) : floor P ≤ ![P.mγ,P.Λ] j := by
    have ha : floor P ≤ P.mγ := (min_le_right _ _).trans (min_le_left _ _)
    have hc : floor P ≤ P.Λ := (min_le_right _ _).trans (min_le_right _ _)
    fin_cases j <;> assumption
  induction n with
  | zero => exact hb i
  | succ n ih =>
    rw [masses]
    refine Fin.addCases (m:=2*n+2) (n:=2) ?_ ?_ i
    · intro x
      rw [Fin.append_left]
      exact ih x
    · intro x
      erw [Fin.append_right]
      exact hb x

theorem Positive.lo {P : Params} (hp : Positive P) : 0 < floor P :=
  lt_min hp.hm (lt_min hp.hγ hp.hΛ)

theorem photon_pow (P : Params) (n : ℕ) {ε : ℝ} (hε : 0 < ε) (k : Vec) :
    photonScalar P.mγ P.Λ ε k ^ (n+1) =
      (factor P n:ℂ) * ∏ i, (denom (masses P n i) ε k)⁻¹ := by
  rw [mass_product P n (fun a => (denom a ε k)⁻¹),photonScalar_eq_prod P.mγ P.Λ hε]
  simp only [factor,ofReal_pow,mul_pow,mul_assoc]

theorem euclidean_pow (P : Params) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    factor P n * ∏ i, (s + masses P n i ^ 2)⁻¹ = photonD P.mγ P.Λ s ^ (n+1) := by
  rw [mass_product P n (fun a => (s+a^2)⁻¹),factor,← mul_pow]
  have ha : s+P.mγ^2 ≠ 0 := by positivity
  have hb : s+P.Λ^2 ≠ 0 := by positivity
  congr 1
  unfold photonD
  field_simp
  ring

theorem mass_eq {P : Params} (hp : Positive P) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) {z : Z}
    (hz : z ∈ Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) (hy : z.2 ≠ 1) :
    factor P n * kernG P.m s 0 (masses P n) z =
      2 * z.2^2 * P.m^2 * photonD P.mγ P.Λ (vpK P.m s z)^(n+1) := by
  have hk := div_pos (kC_pos' hp.hm hs hz) (sub_pos.mpr (lt_of_le_of_ne hz.2.2 hy))
  have hk' : 0 < vpK P.m s z := hk
  rw [kernG_photon_eq 0 (by omega : 0 ≤ 2*n+1) _ (sub_ne_zero.mpr (Ne.symm hy))
    (fun _ => by positivity),← euclidean_pow P n hk']
  rw [pow_zero]
  ring
end
end QED.ChainPilot.Dispersion
end
