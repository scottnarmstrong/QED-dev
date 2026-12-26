/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectralVP
public import QED.FourLoop.SetOne.SpectralCovariance
public import QED.FourLoop.SetOne.SpectralPauli

/-!
# Allow a polynomial in the photon invariant

Spectral degree and degree in k² are tracked separately. Both may reach
three in the four-loop problem.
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
namespace QED.ChainPilot.Spectral
noncomputable section

def power (F : Scalar) (j : ℕ) : Scalar := fun ε s => (s:ℂ)^j * F ε s

inductive Expansion (m : ℝ) (n : ℕ) : Scalar → Prop
| atom {F j} : j ≤ n → Built m 3 F → Expansion m n (power F j)
| add {F G} : Expansion m n F → Expansion m n G → Expansion m n (fun ε s => F ε s + G ε s)

variable {m : ℝ} {n : ℕ} {F G : Scalar}

theorem Expansion.const (hf : Built m 3 F) : Expansion m n F := by
  have h := atom (Nat.zero_le n) hf
  unfold power at h
  simpa using h

theorem Expansion.promote (hf : Expansion m n F) : Expansion m (n+1) F := by
  induction hf with
  | atom hj h => exact atom (by omega) h
  | add _ _ i k => exact i.add k

theorem Expansion.shift (hf : Expansion m n F) : Expansion m (n+1) (fun ε s => (s:ℂ) * F ε s) := by
  induction hf with
  | @atom F j hj h =>
    have hh := atom (Nat.succ_le_succ hj) h
    unfold power at hh ⊢
    simpa only [pow_succ',mul_assoc] using hh
  | add _ _ i k => simpa only [mul_add] using i.add k

variable {P : Params} {N : Num} {p' p : Vec} {s : ℝ}

theorem weighted_pow (P : Params) (f : Vec → ℂ) (p' p : Vec) (j : ℕ) (F : Scalar) :
    weighted P f p' p 0 (power F j) = weighted P f p' p j F := by
  funext ε ℓ
  simp only [weighted,powInt,power,pow_zero,one_mul]
  ring

theorem out_pow (hp : ChainAdmissible P) (hs : 0 ≤ s) {j : ℕ} (hj : j ≤ 3) (F : Scalar) :
    out P s 0 (power F j) =ᵐ[feynmanMeasure] out P s j F := by
  filter_upwards [ae_feynmanMeasure_ne_one] with z hz
  have hk := Kpos hp hs hz.1 hz.2
  have hy : 1-z.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.2)
  have hd (i) : vpK P.m s z + ms8 P i ^ 2 ≠ 0 := by positivity
  unfold out power
  rw [kernG_photon_eq _ (by omega : 0 ≤ 6+1) _ hy hd,
    kernG_photon_eq _ (by omega : j ≤ 6+1) _ hy hd]
  simp only [ofReal_mul,ofReal_pow,pow_zero,ofReal_one]
  ring

theorem Expansion.stable (hp : ChainAdmissible P) (hn : Numerator N)
    (h : Expansion P.m 3 F) : Stable P.m (mat P N 0 F) := by
  induction h with
  | @atom F j hj h =>
    have he : mat P N 0 (power F j) = mat P N j F := by
      funext p' p ε ℓ μ
      ext i k
      simp only [mat,Matrix.of_apply,weighted_pow]
    rw [he]
    exact h.stable hp hn le_rfl hj
  | add _ _ i k =>
    apply (i.add k).congr
    exact fun _ _ _ => .of_forall fun ε ℓ μ a b => (mul_add _ _ _).symm

theorem Expansion.computes (hp : ChainAdmissible P) (hs : IsPairQ P.m p' p)
    (h : Expansion P.m 3 F) : Computes P p' p 0 F := by
  induction h with
  | @atom F j hj h =>
    have hh := h.computes hp hs le_rfl hj
    have he := out_pow hp (s:=qsq p' p) hs.2.2.2.2.le hj F
    unfold Computes
    rw [weighted_pow,integral_congr_ae he]
    exact ⟨hh.1.congr he.symm,hh.2⟩
  | @add F G _ _ i k =>
    have he : out P (qsq p' p) 0 (fun ε s => F ε s + G ε s) =
        fun z => out P (qsq p' p) 0 F z + out P (qsq p' p) 0 G z :=
      funext fun _ => mul_add _ _ _
    unfold Computes
    rw [he,weighted_add,integral_add i.1 k.1,mul_add]
    exact ⟨i.1.add k.1,i.2.add k.2⟩

end
end QED.ChainPilot.Spectral
end
